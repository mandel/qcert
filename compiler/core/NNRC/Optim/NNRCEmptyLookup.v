(*
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

(** A flattened loop whose body, below lets and guards, is a flattened loop
    over the lookup of a lookup [t] that is computed outside of the first loop:

    flatten { ... flatten { e | n in t } ... | y in u }

    When [t] is empty so is the result. [t] is computed once, before the loop,
    and the loop is run only if it is not empty:

    let z = t in if count(z) <= 0 then {} else flatten { ... flatten { e | n in z } ... | y in u }

    When [t] is not outside of the next loop around, nothing more happens;
    when it is, the test moves out of that loop too. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Lia.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import cNNRCShadow.
Require Import NNRCRewriteUtil.
Require Import NNRCRewrite.
Require Import TNNRCRewrite.
Require Import NNRCGuardLookup.
Require Import NNRCHoistLookup.

(* The first variable of an environment is looked up. *)
Local Ltac lookup_first :=
  match goal with
  | |- context [if ?c then Some _ else _] => destruct c
  | H: (if ?c then Some _ else _) = Some _ |- _ => destruct c; [inversion H; clear H; subst| ]
  end; [ |unfold Equivalence.equiv, complement in *; congruence].

Section NNRCEmptyLookup.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** A chain of at least two lookups. *)
    Definition empty_lookup_chain (t:nnrc) : bool :=
      match t with
      | NNRCBinop (OpBagLookup _) (NNRCBinop (OpBagLookup _) _ _) _ => true
      | _ => false
      end.

    (** [let z = t in if count(z) <= 0 then {} else e] *)
    Definition empty_lookup_guard (z:var) (t e:nnrc) : nnrc :=
      NNRCLet z t
        (NNRCIf (NNRCBinop OpLe (NNRCUnop OpCount (NNRCVar z)) (NNRCConst (dnat 0)))
                (NNRCConst (dcoll nil))
                e).

    (** [e] when [NNRCLet x t b] is [empty_lookup_guard x t e]. *)
    Definition empty_lookup_guarded (x:var) (b:nnrc) : option nnrc :=
      match b with
      | NNRCIf (NNRCBinop OpLe (NNRCUnop OpCount (NNRCVar x')) (NNRCConst (dnat Z0)))
               (NNRCConst (dcoll nil)) e =>
        if string_dec x' x then Some e else None
      | _ => None
      end.

    (** The first chain of lookups [t] computed outside of the loop on [y] that
        is met going down the lets and the guards of its body [b], and [b] with
        [z] in place of [t]. [t] is the collection of a flattened loop, or the
        value of a test that this rewrite made for a loop inside of [b]; that
        test is then removed.

        The guards are the ifs and the eithers with an empty branch, on either
        side: a test made by this rewrite has an empty then-branch, and the
        walk goes through it to the chains below. *)
    Fixpoint empty_lookup_walk (y z:var) (sc:guard_scope) (b:nnrc) : option (nnrc * nnrc) :=
      match b with
      | NNRCUnop OpFlatten (NNRCFor n t e) =>
        if empty_lookup_chain t && guard_outer y sc t
        then Some (t, NNRCUnop OpFlatten (NNRCFor n (NNRCVar z) e))
        else None
      | NNRCLet x e b1 =>
        match (if empty_lookup_chain e && guard_outer y sc e
               then empty_lookup_guarded x b1 else None) with
        | Some b2 => Some (e, nnrc_rename_lazy b2 x z)
        | None =>
          match empty_lookup_walk y z ((x, GuardUnknown)::sc) b1 with
          | Some (t, b1') => Some (t, NNRCLet x e b1')
          | None => None
          end
        end
      | NNRCIf c b1 b2 =>
        if guard_empty b2
        then
          match empty_lookup_walk y z sc b1 with
          | Some (t, b1') => Some (t, NNRCIf c b1' b2)
          | None => None
          end
        else if guard_empty b1
        then
          match empty_lookup_walk y z sc b2 with
          | Some (t, b2') => Some (t, NNRCIf c b1 b2')
          | None => None
          end
        else None
      | NNRCEither e xl b1 xr b2 =>
        if guard_empty b2
        then
          match empty_lookup_walk y z ((xl, GuardUnknown)::sc) b1 with
          | Some (t, b1') => Some (t, NNRCEither e xl b1' xr b2)
          | None => None
          end
        else if guard_empty b1
        then
          match empty_lookup_walk y z ((xr, GuardUnknown)::sc) b2 with
          | Some (t, b2') => Some (t, NNRCEither e xl b1 xr b2')
          | None => None
          end
        else None
      | _ => None
      end.

    Definition tfor_empty_lookup_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCUnop OpFlatten (NNRCFor y t b) =>
        let z := fresh_var "tlk$"%string (nnrc_vars e) in
        match empty_lookup_walk y z nil b with
        | Some (t0, b') => empty_lookup_guard z t0 (NNRCUnop OpFlatten (NNRCFor y t b'))
        | None => e
        end
      | _ => e
      end.

    Lemma empty_lookup_guarded_some x t b e :
      empty_lookup_guarded x b = Some e -> NNRCLet x t b = empty_lookup_guard x t e.
    Proof.
      unfold empty_lookup_guarded, empty_lookup_guard; intros H.
      repeat match type of H with
             | (if string_dec ?a ?b then _ else _) = _ => destruct (string_dec a b)
             | match ?a with _ => _ end = _ => destruct a; try discriminate
             end; try discriminate.
      inversion H; subst; reflexivity.
    Qed.

    Lemma empty_lookup_guard_fresh (x z:var) t e :
      ~ In z (nnrc_free_vars (empty_lookup_guard x t e)) ->
      ~ In z (nnrc_bound_vars (empty_lookup_guard x t e)) ->
      x <> z /\ ~ In z (nnrc_free_vars e) /\ ~ In z (nnrc_bound_vars e).
    Proof.
      simpl; rewrite !in_app_iff; intros Hf Hb.
      assert (Hx: x <> z) by tauto.
      repeat split; try tauto.
      intros Hin; apply Hf; right.
      assert (Hr: In z (remove string_eqdec x (nnrc_free_vars e)))
        by (apply in_in_remove; [congruence|exact Hin]).
      match goal with |- In _ (if ?c then _ else _) => destruct c end;
        [exact Hr|right; exact Hr].
    Qed.

    (** The two ways to find a chain in a let: its value, when the let is a
        test made by this rewrite, or a chain below it. *)
    Lemma empty_lookup_walk_let_cases (y z:var) sc x e b t b' :
      empty_lookup_walk y z sc (NNRCLet x e b) = Some (t, b') ->
      (exists b2, NNRCLet x e b = empty_lookup_guard x e b2
                  /\ guard_outer y sc e = true
                  /\ t = e /\ b' = nnrc_rename_lazy b2 x z)
      \/ (exists b1', empty_lookup_walk y z ((x,GuardUnknown)::sc) b = Some (t, b1')
                      /\ b' = NNRCLet x e b1').
    Proof.
      simpl; intros H.
      destruct (if empty_lookup_chain e && guard_outer y sc e
                then empty_lookup_guarded x b else None) as [b2| ] eqn:Hg.
      - left; exists b2; inversion H; subst.
        destruct (empty_lookup_chain t); try discriminate.
        destruct (guard_outer y sc t); try discriminate.
        simpl in Hg; repeat split; trivial.
        apply empty_lookup_guarded_some; exact Hg.
      - right.
        destruct (empty_lookup_walk y z _ b) as [[t0 b1']| ]; try discriminate.
        inversion H; subst; eauto.
    Qed.

    (** ** Size *)

    (** The test has size 8. The rewrite adds one, or moves one: the size never
        decreases, while a phase of the optimizer keeps its passes only if they
        make the term smaller. *)
    Lemma empty_lookup_walk_size (y z:var) b : forall sc t b',
      empty_lookup_walk y z sc b = Some (t, b') ->
      nnrc_size t + nnrc_size b' = nnrc_size b + 1
      \/ nnrc_size t + nnrc_size b' + 7 = nnrc_size b.
    Proof.
      induction b; intros sc t b' H; try discriminate.
      - destruct u; try discriminate.
        destruct b; try discriminate.
        simpl in H.
        destruct (empty_lookup_chain b1 && guard_outer y sc b1); try discriminate.
        inversion H; subst; simpl; lia.
      - destruct (empty_lookup_walk_let_cases _ _ _ _ _ _ _ _ H)
          as [[b3 [Hb [_ [? ?]]]]|[b1' [Hw ?]]]; subst.
        + right; rewrite Hb; unfold empty_lookup_guard.
          rewrite nnrc_rename_lazy_size; simpl; lia.
        + apply IHb2 in Hw; simpl; lia.
      - simpl in H; destruct (guard_empty b3).
        + destruct (empty_lookup_walk y z sc b2) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst; apply IHb2 in Hw; simpl; lia.
        + destruct (guard_empty b2); try discriminate.
          destruct (empty_lookup_walk y z sc b3) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst; apply IHb3 in Hw; simpl; lia.
      - simpl in H; destruct (guard_empty b3).
        + destruct (empty_lookup_walk y z _ b2) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst; apply IHb2 in Hw; simpl; lia.
        + destruct (guard_empty b2); try discriminate.
          destruct (empty_lookup_walk y z _ b3) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst; apply IHb3 in Hw; simpl; lia.
    Qed.

    Lemma tfor_empty_lookup_fun_size e :
      nnrc_size (tfor_empty_lookup_fun e) = nnrc_size e
      \/ nnrc_size (tfor_empty_lookup_fun e) = nnrc_size e + 8.
    Proof.
      destruct e; auto.
      destruct u; auto.
      destruct e; auto.
      unfold tfor_empty_lookup_fun.
      match goal with
      | |- context [empty_lookup_walk ?y ?z ?sc ?b] =>
        destruct (empty_lookup_walk y z sc b) as [[t0 b']| ] eqn:Hw; auto
      end.
      apply empty_lookup_walk_size in Hw; unfold empty_lookup_guard; simpl; lia.
    Qed.

    (** ** Evaluation *)

    Lemma lookup_hoist_new {A} (ext env:list (var*A)) (y z:var) d v :
      ~ In z (map fst ext) -> z <> y ->
      lookup equiv_dec (ext ++ (y,d)::(z,v)::env) z = Some v.
    Proof.
      intros Hz Hy.
      rewrite <- (lookup_hoist_front ext env y z d v z Hz Hy).
      simpl; lookup_first; reflexivity.
    Qed.

    Lemma empty_lookup_guard_eval h cenv (env:bindings) z t e l :
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base t) = Some (dcoll l) ->
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base (empty_lookup_guard z t e))
      = match l with
        | nil => Some (dcoll nil)
        | _ => @nnrc_core_eval _ h cenv ((z,dcoll l)::env) (nnrc_to_nnrc_base e)
        end.
    Proof.
      intros Et; simpl; rewrite Et.
      lookup_first; destruct l; reflexivity.
    Qed.
  End rewrite.

  (** ** Correctness *)
  Section typing.
    Context {m:basic_model}.

    Lemma empty_lookup_guard_type τcenv (τenv:tbindings) z t e τ₁ τ :
      nnrc_type τcenv τenv t (Coll τ₁) ->
      nnrc_type τcenv ((z,Coll τ₁)::τenv) (NNRCConst (dcoll nil)) τ ->
      nnrc_type τcenv ((z,Coll τ₁)::τenv) e τ ->
      nnrc_type τcenv τenv (empty_lookup_guard z t e) τ.
    Proof.
      intros Tt Tnil Te; unfold nnrc_type; simpl.
      econstructor; [exact Tt| ].
      econstructor; [ |exact Tnil|exact Te].
      econstructor; [apply type_OpLe| |constructor; constructor].
      econstructor; [apply type_OpCount|constructor; simpl].
      lookup_first; reflexivity.
    Qed.

    Lemma empty_lookup_guard_type_inv τcenv (τenv:tbindings) z t e τ :
      nnrc_type τcenv τenv (empty_lookup_guard z t e) τ ->
      exists τ₁, nnrc_type τcenv τenv t (Coll τ₁)
                 /\ nnrc_type τcenv ((z,Coll τ₁)::τenv) e τ.
    Proof.
      intros Ht; unfold nnrc_type in Ht; simpl in Ht.
      inversion Ht; clear Ht; subst.
      match goal with H: nnrc_core_type _ _ (NNRCIf _ _ _) _ |- _ => inversion H; clear H; subst end.
      match goal with H: nnrc_core_type _ _ (NNRCBinop _ _ _) _ |- _ => inversion H; clear H; subst end.
      match goal with H: binary_op_type OpLe _ _ _ |- _ => inversion H; clear H; subst end.
      match goal with H: nnrc_core_type _ _ (NNRCUnop _ _) _ |- _ => inversion H; clear H; subst end.
      match goal with H: unary_op_type OpCount _ _ |- _ => inversion H; clear H; subst end.
      match goal with H: nnrc_core_type _ _ (NNRCVar _) _ |- _ => inversion H; clear H; subst end.
      simpl in *.
      lookup_first.
      eexists; split; eassumption.
    Qed.

    (** The chain has the type of a collection outside of the loop, and the
        new body has the type of the old one. *)
    Lemma empty_lookup_walk_type τcenv (y z:var) τ₁ (τenv:tbindings) b :
      forall (sc:guard_scope) (ext:tbindings) t b1 τ,
        map fst ext = map fst sc ->
        z <> y -> ~ In z (map fst sc) ->
        ~ In z (nnrc_free_vars b) -> ~ In z (nnrc_bound_vars b) ->
        empty_lookup_walk y z sc b = Some (t, b1) ->
        nnrc_type τcenv (ext ++ (y,τ₁)::τenv) b τ ->
        exists τt,
          nnrc_type τcenv τenv t (Coll τt)
          /\ nnrc_type τcenv (ext ++ (y,τ₁)::(z,Coll τt)::τenv) b1 τ.
    Proof.
      induction b; intros sc ext t b' τ Hl Hy Hz Hf Hb H Ht; try discriminate.
      - (* the loop over the chain *)
        destruct u; try discriminate.
        destruct b as [ | | | | | |n t0 e| | | ]; try discriminate.
        simpl in H.
        destruct (empty_lookup_chain t0 && guard_outer y sc t0) eqn:Ho; try discriminate.
        apply andb_prop in Ho; destruct Ho as [_ Ho].
        inversion H; subst.
        unfold nnrc_type in Ht; simpl in Ht, Hf, Hb; rewrite in_app_iff in *.
        inversion Ht; clear Ht; subst.
        match goal with H: nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _ => inversion H; clear H; subst end.
        eexists; split; [eapply guard_outer_type; eauto| ].
        unfold nnrc_type; simpl.
        econstructor; [eassumption| ].
        econstructor.
        + constructor; apply lookup_hoist_new; [rewrite <- Hl in Hz; exact Hz|exact Hy].
        + match goal with
          | |- nnrc_core_type _ (?p::_) _ _ =>
            apply (type_hoist τcenv (p::ext)); [ |eassumption]
          end.
          apply (hoist_fresh_below n); tauto.
      - (* let *)
        destruct (empty_lookup_walk_let_cases _ _ _ _ _ _ _ _ H)
          as [[b3 [Hg [Ho [? ?]]]]|[b1' [Hw ?]]]; subst.
        + (* the test that moves *)
          rewrite Hg in Ht, Hf, Hb.
          apply empty_lookup_guard_type_inv in Ht; destruct Ht as [τt [Te Tb]].
          exists τt; split.
          * eapply guard_outer_type; eauto.
          * destruct (empty_lookup_guard_fresh _ _ _ _ Hf Hb) as [Hx [Hf' Hb']].
            apply type_hoist_rename; trivial.
            rewrite Hl; exact Hz.
        + unfold nnrc_type in Ht; simpl in Ht, Hf, Hb; rewrite in_app_iff in *.
          inversion Ht; subst.
          match goal with
          | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ =>
            edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,t)::ext)) as [τt [Te Tb]];
              try exact Hw; try eassumption
          end; simpl; trivial; try tauto; try (f_equal; exact Hl).
          * apply (hoist_fresh_below v); tauto.
          * exists τt; split; trivial.
            unfold nnrc_type; simpl; econstructor; [ |exact Tb].
            apply type_hoist; [tauto|eassumption].
      - (* if *)
        simpl in H, Hf, Hb; rewrite !in_app_iff in *.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        destruct (guard_empty b3).
        + destruct (empty_lookup_walk y z sc b2) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          edestruct (IHb2 sc ext) as [τt [Te Tb]];
            try exact Hw; try eassumption; try tauto.
          exists τt; split; trivial.
          unfold nnrc_type; simpl; econstructor; [ |exact Tb| ];
            (apply type_hoist; [tauto|eassumption]).
        + destruct (guard_empty b2); try discriminate.
          destruct (empty_lookup_walk y z sc b3) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          edestruct (IHb3 sc ext) as [τt [Te Tb]];
            try exact Hw; try eassumption; try tauto.
          exists τt; split; trivial.
          unfold nnrc_type; simpl; econstructor; [ | |exact Tb];
            (apply type_hoist; [tauto|eassumption]).
      - (* either *)
        simpl in H, Hf, Hb; rewrite !in_app_iff in *.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        destruct (guard_empty b3).
        + destruct (empty_lookup_walk y z _ b2) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          match goal with
          | H1: nnrc_core_type _ ((v,?t)::_) (nnrc_to_nnrc_base b2) _ |- _ =>
            edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,t)::ext)) as [τt [Te Tb]];
              try exact Hw; try eassumption
          end; simpl; trivial; try tauto; try (f_equal; exact Hl).
          * apply (hoist_fresh_below v); tauto.
          * exists τt; split; trivial.
            unfold nnrc_type; simpl; econstructor; [ |exact Tb| ].
            -- apply type_hoist; [tauto|eassumption].
            -- match goal with
               | |- nnrc_core_type _ (?p::_) _ _ =>
                 apply (type_hoist τcenv (p::ext)); [ |eassumption]
               end.
               apply (hoist_fresh_below v0); tauto.
        + destruct (guard_empty b2); try discriminate.
          destruct (empty_lookup_walk y z _ b3) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          match goal with
          | H1: nnrc_core_type _ ((v0,?t)::_) (nnrc_to_nnrc_base b3) _ |- _ =>
            edestruct (IHb3 ((v0,GuardUnknown)::sc) ((v0,t)::ext)) as [τt [Te Tb]];
              try exact Hw; try eassumption
          end; simpl; trivial; try tauto; try (f_equal; exact Hl).
          * apply (hoist_fresh_below v0); tauto.
          * exists τt; split; trivial.
            unfold nnrc_type; simpl; econstructor; [ | |exact Tb].
            -- apply type_hoist; [tauto|eassumption].
            -- match goal with
               | |- nnrc_core_type _ (?p::_) _ _ =>
                 apply (type_hoist τcenv (p::ext)); [ |eassumption]
               end.
               apply (hoist_fresh_below v); tauto.
    Qed.

    (** The two bodies are equal, and they are empty when the chain is. *)
    Lemma empty_lookup_walk_eval τcenv cenv (y z:var) d (env:bindings) b :
      forall (sc:guard_scope) (ext:bindings) τenv t b1 τ l,
        bindings_type cenv τcenv ->
        bindings_type (ext ++ (y,d)::env) τenv ->
        nnrc_type τcenv τenv b τ ->
        map fst ext = map fst sc ->
        z <> y -> ~ In z (map fst sc) ->
        ~ In z (nnrc_free_vars b) -> ~ In z (nnrc_bound_vars b) ->
        empty_lookup_walk y z sc b = Some (t, b1) ->
        @nnrc_core_eval _ brand_relation_brands cenv env (nnrc_to_nnrc_base t) = Some (dcoll l) ->
        (l <> nil ->
         @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::(z,dcoll l)::env) (nnrc_to_nnrc_base b1)
         = @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b))
        /\ (l = nil ->
            @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b)
            = Some (dcoll nil)).
    Proof.
      induction b; try (intros; discriminate);
        intros sc ext τenv t b' τ l Hcenv Henv Ht Hl Hy Hz Hf Hb H Et.
      - (* the loop over the chain *)
        destruct u; try discriminate.
        destruct b as [ | | | | | |n t0 e| | | ]; try discriminate.
        simpl in H.
        destruct (empty_lookup_chain t0 && guard_outer y sc t0) eqn:Ho; try discriminate.
        apply andb_prop in Ho; destruct Ho as [_ Ho].
        inversion H; subst.
        simpl in Hf, Hb; rewrite in_app_iff in *.
        rewrite !flatten_for_leaf_eval.
        rewrite (guard_outer_eval _ cenv y sc ext env d t Hl Ho), Et.
        split; intros Hnil; [ |subst l; reflexivity].
        assert (Ez: nnrc_core_eval brand_relation_brands cenv (ext ++ (y,d)::(z,dcoll l)::env)
                                   (nnrc_to_nnrc_base (NNRCVar z)) = Some (dcoll l))
          by (apply lookup_hoist_new; [rewrite <- Hl in Hz; exact Hz|exact Hy]).
        rewrite Ez; simpl; f_equal.
        apply lift_flat_map_ext; intros x _.
        rewrite (eval_hoist _ cenv ((n,x)::ext) env y z d (dcoll l) e); [reflexivity| ].
        apply (hoist_fresh_below n); tauto.
      - (* let *)
        destruct (empty_lookup_walk_let_cases _ _ _ _ _ _ _ _ H)
          as [[b3 [Hg [Ho [? ?]]]]|[b1' [Hw ?]]]; subst.
        + (* the test that moves *)
          rewrite Hg in *.
          assert (Et': nnrc_core_eval brand_relation_brands cenv (ext ++ (y,d)::env)
                                      (nnrc_to_nnrc_base b1) = Some (dcoll l))
            by (rewrite (guard_outer_eval _ cenv y sc ext env d b1 Hl Ho); exact Et).
          rewrite (empty_lookup_guard_eval _ cenv _ v b1 b3 l Et').
          split; intros Hnil; [ |subst l; reflexivity].
          destruct l as [|d0 l]; [congruence| ].
          destruct (empty_lookup_guard_fresh _ _ _ _ Hf Hb) as [Hx [Hf' Hb']].
          apply eval_hoist_rename; trivial.
          rewrite Hl; exact Hz.
        + unfold nnrc_type in Ht; simpl in Ht, Hf, Hb; rewrite in_app_iff in *.
          inversion Ht; subst.
          match goal with
          | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ =>
            destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
              as [w [Ew Tw]];
            assert (Henv': bindings_type (((v,w)::ext) ++ (y,d)::env) ((v,t)::τenv))
              by (constructor; [split; [reflexivity|exact Tw]|exact Henv])
          end.
          edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,w)::ext)) as [IHl IHr];
            try exact Henv'; try exact Hw; try exact Et; try eassumption;
            simpl; try tauto; try (f_equal; exact Hl).
          * apply (hoist_fresh_below v); tauto.
          * split; intros Hnil; simpl.
            -- rewrite (eval_hoist _ cenv ext env y z d (dcoll l) b1) by tauto; rewrite Ew.
               exact (IHl Hnil).
            -- rewrite Ew; exact (IHr Hnil).
      - (* if *)
        simpl in H, Hf, Hb; rewrite !in_app_iff in *.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) Bool |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        apply data_type_Bool_inv in Tw; destruct Tw as [c Hc]; subst w.
        destruct (guard_empty b3) eqn:He.
        + apply guard_empty_const in He; subst b3.
          destruct (empty_lookup_walk y z sc b2) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          edestruct (IHb2 sc ext) as [IHl IHr];
            try exact Henv; try exact Hw; try exact Et; try eassumption; try tauto.
          split; intros Hnil; simpl.
          * rewrite (eval_hoist _ cenv ext env y z d (dcoll l) b1) by tauto; rewrite Ew; simpl.
            destruct c; [exact (IHl Hnil)|reflexivity].
          * rewrite Ew; simpl.
            destruct c; [exact (IHr Hnil)|reflexivity].
        + (* the then branch is empty *)
          destruct (guard_empty b2) eqn:He2; try discriminate.
          apply guard_empty_const in He2; subst b2.
          destruct (empty_lookup_walk y z sc b3) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          edestruct (IHb3 sc ext) as [IHl IHr];
            try exact Henv; try exact Hw; try exact Et; try eassumption; try tauto.
          split; intros Hnil; simpl.
          * rewrite (eval_hoist _ cenv ext env y z d (dcoll l) b1) by tauto; rewrite Ew; simpl.
            destruct c; [reflexivity|exact (IHl Hnil)].
          * rewrite Ew; simpl.
            destruct c; [reflexivity|exact (IHr Hnil)].
      - (* either *)
        simpl in H, Hf, Hb; rewrite !in_app_iff in *.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) _ |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        destruct (guard_empty b3) eqn:He3.
        + apply guard_empty_const in He3; subst b3.
          destruct (empty_lookup_walk y z _ b2) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          destruct (data_type_Either_inv Tw) as [[w' [? Tw']]|[w' [? Tw']]]; subst w.
          * match goal with
            | Hw' : data_type w' ?t |- _ =>
              assert (Henv': bindings_type (((v,w')::ext) ++ (y,d)::env) ((v,t)::τenv))
                by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
            end.
            edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,w')::ext)) as [IHl IHr];
              try exact Henv'; try exact Hw; try exact Et; try eassumption;
              simpl; try tauto; try (f_equal; exact Hl).
            -- apply (hoist_fresh_below v); tauto.
            -- split; intros Hnil; simpl.
               ++ rewrite (eval_hoist _ cenv ext env y z d (dcoll l) b1) by tauto; rewrite Ew.
                  exact (IHl Hnil).
               ++ rewrite Ew; exact (IHr Hnil).
          * split; intros Hnil; simpl.
            -- rewrite (eval_hoist _ cenv ext env y z d (dcoll l) b1) by tauto; rewrite Ew; reflexivity.
            -- rewrite Ew; reflexivity.
        + destruct (guard_empty b2) eqn:He2; try discriminate.
          apply guard_empty_const in He2; subst b2.
          destruct (empty_lookup_walk y z _ b3) as [[t0 b1']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          destruct (data_type_Either_inv Tw) as [[w' [? Tw']]|[w' [? Tw']]]; subst w.
          * split; intros Hnil; simpl.
            -- rewrite (eval_hoist _ cenv ext env y z d (dcoll l) b1) by tauto; rewrite Ew; reflexivity.
            -- rewrite Ew; reflexivity.
          * match goal with
            | Hw' : data_type w' ?t |- _ =>
              assert (Henv': bindings_type (((v0,w')::ext) ++ (y,d)::env) ((v0,t)::τenv))
                by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
            end.
            edestruct (IHb3 ((v0,GuardUnknown)::sc) ((v0,w')::ext)) as [IHl IHr];
              try exact Henv'; try exact Hw; try exact Et; try eassumption;
              simpl; try tauto; try (f_equal; exact Hl).
            -- apply (hoist_fresh_below v0); tauto.
            -- split; intros Hnil; simpl.
               ++ rewrite (eval_hoist _ cenv ext env y z d (dcoll l) b1) by tauto; rewrite Ew.
                  exact (IHl Hnil).
               ++ rewrite Ew; exact (IHr Hnil).
    Qed.

    (* ♯flatten({ C[t] | y ∈ u })
         ⇒ let z = t in if ♯count(z) <= 0 then {} else ♯flatten({ C[z] | y ∈ u }) *)
    Lemma tnnrc_flatten_for_empty_lookup_arrow (y z:var) (u b t b1:nnrc) :
      z <> y ->
      ~ In z (nnrc_free_vars u) ->
      ~ In z (nnrc_free_vars b) -> ~ In z (nnrc_bound_vars b) ->
      empty_lookup_walk y z nil b = Some (t, b1) ->
      tnnrc_rewrites_to
        (NNRCUnop OpFlatten (NNRCFor y u b))
        (empty_lookup_guard z t (NNRCUnop OpFlatten (NNRCFor y u b1))).
    Proof.
      intros Hy Hzu Hzf Hzb Hw τcenv τenv τout Ht.
      unfold nnrc_type in Ht; simpl in Ht.
      inversion Ht; clear Ht; subst.
      match goal with H: nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _ => inversion H; clear H; subst end.
      match goal with
      | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base u) (Coll ?t1),
        H2: nnrc_core_type _ _ (nnrc_to_nnrc_base b) _ |- _ =>
        rename H1 into Tu; rename H2 into Tb; rename t1 into τe
      end.
      destruct (empty_lookup_walk_type τcenv y z τe τenv b nil nil t b1 _
                  eq_refl Hy (fun x => x) Hzf Hzb Hw Tb) as [τt [Tt Tb1]].
      split.
      - apply (empty_lookup_guard_type _ _ _ _ _ τt); [exact Tt| | ]; unfold nnrc_type; simpl.
        + match goal with H: unary_op_type OpFlatten _ _ |- _ => inversion H; subst end.
          constructor; apply dtcoll; apply Forall_nil.
        + econstructor; [eassumption| ].
          econstructor; [ |exact Tb1].
          apply (@nnrc_type_remove_free_env _ τcenv nil z (Coll τt) τenv u _ Hzu); exact Tu.
      - intros cenv env Hcenv Henv.
        unfold nnrc_eval.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tu)
          as [du [Eu Du]].
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tt)
          as [dt [Et Dt]].
        destruct (data_type_Col_inv Du) as [lu ?]; subst du.
        destruct (data_type_Col_inv Dt) as [l ?]; subst dt.
        assert (Hwalk: forall x, In x lu -> _)
          by (intros x Hx;
              exact (empty_lookup_walk_eval τcenv cenv y z x env b nil nil ((y,τe)::τenv) t b1 _ l
                       Hcenv (Forall2_cons (y,x) (y,τe) (conj eq_refl (dcoll_coll_in_inv Hx Du)) Henv)
                       Tb eq_refl Hy (fun x => x) Hzf Hzb Hw Et)).
        simpl in Hwalk.
        rewrite (empty_lookup_guard_eval _ cenv env z t _ l Et).
        rewrite flatten_for_leaf_eval, Eu; simpl.
        destruct l as [|d l].
        + rewrite lift_flat_map_empty; [reflexivity| ].
          intros x Hx.
          destruct (Hwalk x Hx) as [_ Hnil].
          rewrite (Hnil eq_refl); reflexivity.
        + symmetry.
          transitivity (flatten_for_iter brand_relation_brands cenv ((z,dcoll (d::l))::env) y b1
                          (nnrc_core_eval brand_relation_brands cenv ((z,dcoll (d::l))::env)
                                          (nnrc_to_nnrc_base u)));
            [apply flatten_for_leaf_eval| ].
          rewrite for_eval_not_free, Eu by exact Hzu; simpl.
          f_equal.
          apply lift_flat_map_ext; intros x Hx.
          destruct (Hwalk x Hx) as [Hsome _].
          rewrite Hsome by discriminate; reflexivity.
    Qed.

    Lemma tfor_empty_lookup_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tfor_empty_lookup_fun e).
    Proof.
      destruct e as [ | | | |u e | | | | | ]; try reflexivity.
      destruct u; try reflexivity.
      destruct e as [ | | | | | |y t b | | | ]; try reflexivity.
      unfold tfor_empty_lookup_fun.
      match goal with
      | |- context [fresh_var ?p ?l] =>
        pose proof (fresh_var_fresh p l) as Hfresh; set (z := fresh_var p l) in *
      end.
      clearbody z.
      destruct (empty_lookup_walk y z nil b) as [[t0 b']| ] eqn:Hw; try reflexivity.
      unfold nnrc_vars in Hfresh; simpl in Hfresh.
      rewrite !in_app_iff in Hfresh; simpl in Hfresh; rewrite !in_app_iff in Hfresh.
      assert (Hy: y <> z) by (intros Hyz; apply Hfresh; right; left; exact Hyz).
      apply tnnrc_flatten_for_empty_lookup_arrow; trivial; try tauto; try congruence.
      apply (hoist_fresh_below y); tauto.
    Qed.
  End typing.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Let empty := NNRCConst (dcoll nil).
    Let left_of (e:nnrc) (x:var) (e1:nnrc) : nnrc := NNRCEither e x e1 "r" empty.
    Let column_of (x:var) (s:string) : nnrc := NNRCUnop (OpDot s) (NNRCVar x).
    Let over (x:var) (bag body:nnrc) : nnrc := NNRCUnop OpFlatten (NNRCFor x bag body).
    Let lookup (s:string) (bag key:nnrc) : nnrc :=
      NNRCBinop (OpBagLookup s) bag (NNRCUnop OpLeft key).

    (* the nation of a supplier in TPC-H q21, when its name is the constant *)
    Let nation (key:var) : nnrc :=
      lookup "n_name" (lookup "n_nationkey" (NNRCGetConstant "nation") (NNRCVar key))
             (NNRCConst (dstring "X")).
    Let rows (bag:nnrc) : nnrc := over "n" bag (NNRCUnop OpBag (NNRCVar "n")).
    Let orders (inner:nnrc) : nnrc :=
      over "o" (NNRCGetConstant "orders") (left_of (column_of "o" "o_orderkey") "v" inner).
    Let lineitem (inner:nnrc) : nnrc :=
      over "l" (NNRCGetConstant "lineitem")
        (NNRCLet "c" (column_of "l" "l_commitdate")
           (left_of (NNRCVar "c") "d"
              (NNRCIf (NNRCBinop OpLt (NNRCVar "d") (NNRCConst (dnat 7))) inner empty))).

    (* the loop on the orders *)
    Example tfor_empty_lookup_q21_orders :
      tfor_empty_lookup_fun (orders (rows (nation "s")))
      = empty_lookup_guard "tlk$0" (nation "s") (orders (rows (NNRCVar "tlk$0"))).
    Proof. vm_compute; reflexivity. Qed.

    (* the loop on the lineitems around it: the test moves out of it too *)
    Example tfor_empty_lookup_q21_lineitem :
      tfor_empty_lookup_fun (lineitem (tfor_empty_lookup_fun (orders (rows (nation "s")))))
      = empty_lookup_guard "tlk$1" (nation "s") (lineitem (orders (rows (NNRCVar "tlk$1")))).
    Proof. vm_compute; reflexivity. Qed.

    (* once only: neither the result nor the loops inside of it change again *)
    Example tfor_empty_lookup_once :
      let inner := orders (rows (NNRCVar "tlk$0")) in
      let e := empty_lookup_guard "tlk$0" (nation "s") inner in
      tfor_empty_lookup_fun (orders (rows (nation "s"))) = e
      /\ tfor_empty_lookup_fun e = e
      /\ tfor_empty_lookup_fun inner = inner
      /\ tfor_empty_lookup_fun (rows (NNRCVar "tlk$0")) = rows (NNRCVar "tlk$0").
    Proof. vm_compute; repeat split; reflexivity. Qed.

    (* the chain uses the variable of the loop *)
    Example tfor_empty_lookup_loop_variable :
      let e := orders (rows (nation "o")) in
      tfor_empty_lookup_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the chain uses a variable bound by an either of the body *)
    Example tfor_empty_lookup_inner_variable :
      let e := orders (rows (nation "v")) in
      tfor_empty_lookup_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the same for the test made for an inner loop: it stays where it is *)
    Example tfor_empty_lookup_inner_guard :
      let e := lineitem (tfor_empty_lookup_fun (orders (rows (nation "d")))) in
      tfor_empty_lookup_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* a single lookup *)
    Example tfor_empty_lookup_single :
      let e := orders (rows (lookup "n_nationkey" (NNRCGetConstant "nation") (NNRCVar "s"))) in
      tfor_empty_lookup_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* below a test that stays, since its chain uses the variable of the loop:
       the second chain is tested in front of the loop *)
    Example tfor_empty_lookup_below_test :
      let test e := empty_lookup_guard "tlk$0" (nation "o") e in
      tfor_empty_lookup_fun (orders (test (rows (nation "s"))))
      = empty_lookup_guard "tlk$1" (nation "s") (orders (test (rows (NNRCVar "tlk$1")))).
    Proof. vm_compute; reflexivity. Qed.

    (* the chain below such a test uses the variable that the test binds: it
       stays where it is *)
    Example tfor_empty_lookup_below_test_bound :
      let e := orders (empty_lookup_guard "tlk$0" (nation "o") (rows (nation "tlk$0"))) in
      tfor_empty_lookup_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (** Without types the rewrite is wrong in two ways. The first loop fails in
        a guard, whose condition is not a boolean, and the result does not run
        it since the chain is empty. The second loop has no iteration, and the
        result fails on the chain, which is a lookup in a number. *)
    Example tfor_empty_lookup_untyped h cenv :
      let chain t := lookup "b" (lookup "a" t (NNRCConst (dnat 0))) (NNRCConst (dnat 0)) in
      let e1 := over "y" (NNRCConst (dcoll (dnat 1::nil)))
                  (NNRCIf (NNRCConst (dnat 0)) (rows (chain empty)) empty) in
      let e2 := over "y" empty (rows (chain (NNRCConst (dnat 0)))) in
      (@nnrc_eval _ h cenv nil e1 = None
       /\ @nnrc_eval _ h cenv nil (tfor_empty_lookup_fun e1) = Some (dcoll nil))
      /\ (@nnrc_eval _ h cenv nil e2 = Some (dcoll nil)
          /\ @nnrc_eval _ h cenv nil (tfor_empty_lookup_fun e2) = None).
    Proof. vm_compute; repeat split; reflexivity. Qed.
  End examples.

End NNRCEmptyLookup.
