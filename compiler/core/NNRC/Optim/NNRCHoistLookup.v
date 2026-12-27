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


(** A flattened loop whose body compares a field of the element with the
    content of a left value [e] that is computed outside of the loop, but that
    is matched inside of it:

    flatten { ... either e (left x => ... if y.s = x then b else {} ...) (right _ => {}) ... | y in t }

    [e] cannot be looked up, since the types of the right values of the field
    and of [e] can differ (see [guard_key_needs_type]). The either is moved out
    of the loop, with a fresh variable in place of [x], and the rewrite of
    NNRCGuardLookup.v applies to the loop:

    either e (left z => flatten { ... | y in lookup_s(t, left z) }) (right _ => {}) *)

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

Section NNRCHoistLookup.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** The eithers met going down the lets and the guards of [b], on a value
        that is computed outside of the loop: the value, the variable of the
        right branch, and [b] without the either, where [z] is in place of the
        variable of the left branch. *)
    Fixpoint hoist_walk (y z:var) (sc:guard_scope) (b:nnrc) : list (nnrc * var * nnrc) :=
      match b with
      | NNRCLet x e b1 =>
        map (fun h => (fst h, NNRCLet x e (snd h)))
            (hoist_walk y z ((x, GuardUnknown)::sc) b1)
      | NNRCIf c b1 b2 =>
        if guard_empty b2
        then map (fun h => (fst h, NNRCIf c (snd h) b2)) (hoist_walk y z sc b1)
        else if guard_empty b1
        then map (fun h => (fst h, NNRCIf c b1 (snd h))) (hoist_walk y z sc b2)
        else nil
      | NNRCEither e xl b1 xr b2 =>
        if guard_empty b2
        then
          (if guard_outer y sc e then (e, xr, nnrc_rename_lazy b1 xl z)::nil else nil)
            ++ map (fun h => (fst h, NNRCEither e xl (snd h) xr b2))
                   (hoist_walk y z ((xl, GuardUnknown)::sc) b1)
        else if guard_empty b1
        then map (fun h => (fst h, NNRCEither e xl b1 xr (snd h)))
                 (hoist_walk y z ((xr, GuardUnknown)::sc) b2)
        else nil
      | _ => nil
      end.

    (** The first either that gives a lookup of [left z], once moved. *)
    Fixpoint hoist_pick (y z:var) (l:list (nnrc * var * nnrc))
      : option (nnrc * var * nnrc * (string * nnrc * nnrc)) :=
      match l with
      | nil => None
      | (e, xr, b)::l' =>
        match guard_walk y nil nil b with
        | Some (s, NNRCUnop OpLeft (NNRCVar x), b') =>
          if string_dec x z
          then Some (e, xr, b, (s, NNRCUnop OpLeft (NNRCVar x), b'))
          else hoist_pick y z l'
        | _ => hoist_pick y z l'
        end
      end.

    (** The loops where [tfor_guard_lookup_fun] looks up a key with a free
        variable are left to it. When it would look up a constant, a key found
        by moving an either is better: see [guard_walk]. *)
    Definition tfor_hoist_lookup_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCUnop OpFlatten (NNRCFor y t b) =>
        if match guard_walk y nil nil b with
           | Some (_, k, _) => guard_closed k
           | None => true
           end
        then
          let z := fresh_var "hoist$"%string (nnrc_vars e) in
          match hoist_pick y z (hoist_walk y z nil b) with
          | Some (e0, xr, _, (s, k, b')) =>
            NNRCEither e0
              z (NNRCUnop OpFlatten (NNRCFor y (guard_lookup_under s k t) b'))
              xr (NNRCConst (dcoll nil))
          | None => e
          end
        else e
      | _ => e
      end.

    Lemma hoist_pick_some y z l e xr b s k b' :
      hoist_pick y z l = Some (e, xr, b, (s, k, b')) ->
      In (e, xr, b) l /\ guard_walk y nil nil b = Some (s, k, b').
    Proof.
      induction l as [|[[e0 xr0] b0] l IHl]; simpl; try discriminate.
      intros H.
      assert (Hl: hoist_pick y z l = Some (e, xr, b, (s, k, b')) ->
                  ((e0, xr0, b0) = (e, xr, b) \/ In (e, xr, b) l)
                  /\ guard_walk y nil nil b = Some (s, k, b'))
        by (intros Hp; destruct (IHl Hp); auto).
      destruct (guard_walk y nil nil b0) as [[[s0 k0] b0']| ] eqn:Hw; auto.
      destruct k0 as [ | | | |u k0| | | | | ]; auto.
      destruct u; auto.
      destruct k0; auto.
      destruct (string_dec v z); auto.
      inversion H; subst; auto.
    Qed.

    (** ** Size *)

    Lemma hoist_walk_size (y z:var) b : forall sc e xr b1,
      In (e, xr, b1) (hoist_walk y z sc b) ->
      nnrc_size e + nnrc_size b1 + 2 = nnrc_size b.
    Proof.
      induction b; intros sc e xr b' H; simpl in H; try contradiction.
      - apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
        inversion H; subst; apply IHb2 in Hin; simpl; lia.
      - destruct (guard_empty b3).
        + apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst; apply IHb2 in Hin; simpl; lia.
        + destruct (guard_empty b2); try contradiction.
          apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst; apply IHb3 in Hin; simpl; lia.
      - destruct (guard_empty b3) eqn:He.
        + apply guard_empty_const in He; subst b3.
          apply in_app_iff in H; destruct H as [H|H].
          * destruct (guard_outer y sc b1); [ |contradiction].
            destruct H as [H|H]; [ |contradiction].
            inversion H; subst.
            rewrite nnrc_rename_lazy_size; simpl; lia.
          * apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
            inversion H; subst; apply IHb2 in Hin; simpl; lia.
        + destruct (guard_empty b2); try contradiction.
          apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst; apply IHb3 in Hin; simpl; lia.
    Qed.

    Lemma tfor_hoist_lookup_fun_size e :
      tfor_hoist_lookup_fun e = e \/ nnrc_size (tfor_hoist_lookup_fun e) < nnrc_size e.
    Proof.
      destruct e; auto.
      destruct u; auto.
      destruct e; auto.
      unfold tfor_hoist_lookup_fun.
      match goal with |- context [if ?c then _ else _] => destruct c end; auto.
      match goal with
      | |- context [hoist_pick ?y ?z ?l] =>
        destruct (hoist_pick y z l) as [[[[e0 xr] b] [[s k] b']]| ] eqn:Hp; auto
      end.
      apply hoist_pick_some in Hp; destruct Hp as [Hin Hw].
      apply hoist_walk_size in Hin; apply guard_walk_size in Hw.
      right; simpl; rewrite guard_lookup_under_size; simpl; lia.
    Qed.

    (** ** Freshness *)

    Lemma hoist_fresh_below (x z:var) l :
      x <> z -> ~ In z (remove string_eqdec x l) -> ~ In z l.
    Proof.
      intros Hx Hz Hin; apply Hz.
      apply in_in_remove; auto.
    Qed.

    (** The environment of the loop with [z] below the element: only the value
        of [z] changes. *)
    Lemma lookup_hoist {A} (ext env:list (var*A)) (y z:var) d v x :
      x <> z ->
      lookup equiv_dec (ext ++ (y,d)::(z,v)::env) x
      = lookup equiv_dec (ext ++ (y,d)::env) x.
    Proof.
      intros Hx.
      induction ext as [|[w u] ext IH]; simpl.
      - destruct (equiv_dec x y); trivial.
        destruct (equiv_dec x z); trivial.
        unfold Equivalence.equiv in *; congruence.
      - rewrite IH; reflexivity.
    Qed.

    Lemma lookup_hoist_front {A} (ext env:list (var*A)) (y z:var) d v x :
      ~ In z (map fst ext) -> z <> y ->
      lookup equiv_dec ((z,v)::ext ++ (y,d)::env) x
      = lookup equiv_dec (ext ++ (y,d)::(z,v)::env) x.
    Proof.
      intros Hz Hy.
      destruct (string_dec x z) as [Hx|Hx].
      - subst x; simpl.
        destruct (equiv_dec z z); [ |unfold Equivalence.equiv, complement in *; congruence].
        induction ext as [|[w u] ext IH]; simpl in *.
        + destruct (equiv_dec z y); [unfold Equivalence.equiv in *; congruence| ].
          destruct (equiv_dec z z); unfold Equivalence.equiv, complement in *; congruence.
        + destruct (equiv_dec z w); [unfold Equivalence.equiv in *; subst; tauto| ].
          apply IH; tauto.
      - rewrite lookup_hoist by exact Hx; simpl.
        destruct (equiv_dec x z); trivial.
        unfold Equivalence.equiv in *; congruence.
    Qed.

    Lemma eval_hoist h cenv (ext env:bindings) (y z:var) d v e :
      ~ In z (nnrc_free_vars e) ->
      @nnrc_core_eval _ h cenv (ext ++ (y,d)::(z,v)::env) (nnrc_to_nnrc_base e)
      = @nnrc_core_eval _ h cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base e).
    Proof.
      intros Hz.
      apply nnrc_core_eval_lookup_equiv_on.
      rewrite <- nnrc_to_nnrc_base_free_vars_same.
      intros x Hx; apply lookup_hoist; intros Hxz; subst; contradiction.
    Qed.

    Lemma eval_hoist_rename h cenv (ext env:bindings) (y z x:var) d v e :
      ~ In z (map fst ext) -> z <> y -> x <> z ->
      ~ In z (nnrc_free_vars e) -> ~ In z (nnrc_bound_vars e) ->
      @nnrc_core_eval _ h cenv (ext ++ (y,d)::(z,v)::env)
                      (nnrc_to_nnrc_base (nnrc_rename_lazy e x z))
      = @nnrc_core_eval _ h cenv ((x,v)::ext ++ (y,d)::env) (nnrc_to_nnrc_base e).
    Proof.
      intros Hz Hy Hx Hf Hb.
      transitivity (@nnrc_core_eval _ h cenv ((z,v)::ext ++ (y,d)::env)
                                    (nnrc_to_nnrc_base (nnrc_rename_lazy e x z))).
      - apply nnrc_core_eval_lookup_equiv_on.
        intros w _; symmetry; apply lookup_hoist_front; assumption.
      - unfold nnrc_rename_lazy.
        destruct (equiv_dec x z); [unfold Equivalence.equiv in *; contradiction| ].
        apply (@nnrc_eval_cons_subst _ h cenv e (ext ++ (y,d)::env) x v z Hf Hb).
    Qed.

    Lemma lift_flat_map_empty {A B} (f:A -> option (list B)) l :
      (forall x, In x l -> f x = Some nil) -> lift_flat_map f l = Some nil.
    Proof.
      induction l; simpl; intros H; trivial.
      rewrite H by auto; rewrite IHl by auto; reflexivity.
    Qed.
  End rewrite.

  (** ** Correctness *)
  Section typing.
    Context {m:basic_model}.

    Lemma type_hoist τcenv (ext τenv:tbindings) (y z:var) τ₁ τz e τ :
      ~ In z (nnrc_free_vars e) ->
      nnrc_type τcenv (ext ++ (y,τ₁)::τenv) e τ ->
      nnrc_type τcenv (ext ++ (y,τ₁)::(z,τz)::τenv) e τ.
    Proof.
      intros Hz Ht.
      pose proof (@nnrc_type_remove_free_env _ τcenv (ext ++ (y,τ₁)::nil) z τz τenv e τ Hz) as H.
      rewrite <- !app_assoc in H; simpl in H.
      apply H; exact Ht.
    Qed.

    Lemma type_hoist_rename τcenv (ext τenv:tbindings) (y z x:var) τ₁ τz e τ :
      ~ In z (map fst ext) -> z <> y -> x <> z ->
      ~ In z (nnrc_free_vars e) -> ~ In z (nnrc_bound_vars e) ->
      nnrc_type τcenv ((x,τz)::ext ++ (y,τ₁)::τenv) e τ ->
      nnrc_type τcenv (ext ++ (y,τ₁)::(z,τz)::τenv) (nnrc_rename_lazy e x z) τ.
    Proof.
      intros Hz Hy Hx Hf Hb Ht.
      assert (Heq: lookup_equiv ((z,τz)::ext ++ (y,τ₁)::τenv) (ext ++ (y,τ₁)::(z,τz)::τenv))
        by (intros w; apply lookup_hoist_front; assumption).
      apply (nnrc_type_lookup_equiv_prop _ _ eq_refl _ _ Heq _ _ eq_refl _ _ eq_refl).
      unfold nnrc_rename_lazy.
      destruct (equiv_dec x z); [unfold Equivalence.equiv in *; contradiction| ].
      apply nnrc_type_cons_subst; assumption.
    Qed.

    Lemma hoist_walk_type τcenv (y z:var) τ₁ (τenv:tbindings) b :
      forall (sc:guard_scope) (ext:tbindings) e xr b1 τ,
        map fst ext = map fst sc ->
        z <> y -> ~ In z (map fst sc) ->
        ~ In z (nnrc_free_vars b) -> ~ In z (nnrc_bound_vars b) ->
        In (e, xr, b1) (hoist_walk y z sc b) ->
        nnrc_type τcenv (ext ++ (y,τ₁)::τenv) b τ ->
        exists τl τr,
          nnrc_type τcenv τenv e (Either τl τr)
          /\ nnrc_type τcenv (ext ++ (y,τ₁)::(z,τl)::τenv) b1 τ.
    Proof.
      induction b; intros sc ext e xr b' τ Hl Hy Hz Hf Hb H Ht; simpl in H; try contradiction;
        simpl in Hf, Hb; unfold nnrc_type in Ht; simpl in Ht.
      - (* let *)
        rewrite in_app_iff in *.
        apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
        inversion H; subst; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ =>
          edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,t)::ext)) as [τl [τr [Te Tb]]];
            try exact Hin; try eassumption
        end; simpl; trivial; try tauto; try (f_equal; exact Hl).
        + apply (hoist_fresh_below v); tauto.
        + exists τl; exists τr; split; trivial.
          unfold nnrc_type; simpl; econstructor; [ |exact Tb].
          apply type_hoist; [tauto|eassumption].
      - (* if *)
        rewrite !in_app_iff in *.
        destruct (guard_empty b3).
        + apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst; inversion Ht; subst.
          edestruct (IHb2 sc ext) as [τl [τr [Te Tb]]];
            try exact Hin; try eassumption; try tauto.
          exists τl; exists τr; split; trivial.
          unfold nnrc_type; simpl; econstructor; [ |exact Tb| ];
            (apply type_hoist; [tauto|eassumption]).
        + destruct (guard_empty b2); try contradiction.
          apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst; inversion Ht; subst.
          edestruct (IHb3 sc ext) as [τl [τr [Te Tb]]];
            try exact Hin; try eassumption; try tauto.
          exists τl; exists τr; split; trivial.
          unfold nnrc_type; simpl; econstructor; [ | |exact Tb];
            (apply type_hoist; [tauto|eassumption]).
      - (* either *)
        rewrite !in_app_iff in *.
        inversion Ht; subst.
        destruct (guard_empty b3).
        + apply in_app_iff in H; destruct H as [H|H].
          * (* the either that moves *)
            destruct (guard_outer y sc b1) eqn:Ho; [ |contradiction].
            destruct H as [H|H]; [ |contradiction].
            inversion H; subst.
            do 2 eexists; split.
            -- eapply guard_outer_type; eauto.
            -- apply type_hoist_rename; trivial; try tauto.
               ++ rewrite Hl; exact Hz.
               ++ apply (hoist_fresh_below v); tauto.
          * apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
            inversion H; subst.
            match goal with
            | H1: nnrc_core_type _ ((v,?t)::_) (nnrc_to_nnrc_base b2) _ |- _ =>
              edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,t)::ext)) as [τl0 [τr0 [Te Tb]]];
            try exact Hin; try eassumption
            end; simpl; trivial; try tauto; try (f_equal; exact Hl).
            -- apply (hoist_fresh_below v); tauto.
            -- exists τl0; exists τr0; split; trivial.
               unfold nnrc_type; simpl; econstructor; [ |exact Tb| ].
               ++ apply type_hoist; [tauto|eassumption].
               ++ match goal with
                  | |- nnrc_core_type _ (?p::_) _ _ =>
                    apply (type_hoist τcenv (p::ext)); [ |eassumption]
                  end.
                  apply (hoist_fresh_below v0); tauto.
        + destruct (guard_empty b2); try contradiction.
          apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst.
          match goal with
          | H1: nnrc_core_type _ ((v0,?t)::_) (nnrc_to_nnrc_base b3) _ |- _ =>
            edestruct (IHb3 ((v0,GuardUnknown)::sc) ((v0,t)::ext)) as [τl0 [τr0 [Te Tb]]];
            try exact Hin; try eassumption
          end; simpl; trivial; try tauto; try (f_equal; exact Hl).
          * apply (hoist_fresh_below v0); tauto.
          * exists τl0; exists τr0; split; trivial.
            unfold nnrc_type; simpl; econstructor; [ | |exact Tb].
            -- apply type_hoist; [tauto|eassumption].
            -- match goal with
               | |- nnrc_core_type _ (?p::_) _ _ =>
                 apply (type_hoist τcenv (p::ext)); [ |eassumption]
               end.
               apply (hoist_fresh_below v); tauto.
    Qed.

    (** When the value matched is a left value, the body without the either is
        equal to the body; otherwise the body is empty. *)
    Lemma hoist_walk_eval τcenv cenv (y z:var) d (env:bindings) b :
      forall (sc:guard_scope) (ext:bindings) τenv e xr b1 τ r,
        bindings_type cenv τcenv ->
        bindings_type (ext ++ (y,d)::env) τenv ->
        nnrc_type τcenv τenv b τ ->
        map fst ext = map fst sc ->
        z <> y -> ~ In z (map fst sc) ->
        ~ In z (nnrc_free_vars b) -> ~ In z (nnrc_bound_vars b) ->
        In (e, xr, b1) (hoist_walk y z sc b) ->
        @nnrc_core_eval _ brand_relation_brands cenv env (nnrc_to_nnrc_base e) = Some r ->
        (forall v, r = dleft v ->
           @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::(z,v)::env) (nnrc_to_nnrc_base b1)
           = @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b))
        /\ (forall v, r = dright v ->
           @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b)
           = Some (dcoll nil)).
    Proof.
      induction b; intros sc ext τenv e xr b' τ r Hcenv Henv Ht Hl Hy Hz Hf Hb H Er;
        simpl in H; try contradiction;
        simpl in Hf, Hb; unfold nnrc_type in Ht; simpl in Ht.
      - (* let *)
        rewrite in_app_iff in *.
        apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
        inversion H; subst; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]];
          assert (Henv': bindings_type (((v,w)::ext) ++ (y,d)::env) ((v,t)::τenv))
            by (constructor; [split; [reflexivity|exact Tw]|exact Henv])
        end.
        edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,w)::ext)) as [IHl IHr];
          try exact Henv'; try exact Hin; try exact Er; try eassumption;
          simpl; try tauto; try (f_equal; exact Hl).
        + apply (hoist_fresh_below v); tauto.
        + split; intros u Hu; simpl.
          * rewrite (eval_hoist _ cenv ext env y z d u b1) by tauto; rewrite Ew.
            exact (IHl u Hu).
          * rewrite Ew; exact (IHr u Hu).
      - (* if *)
        rewrite !in_app_iff in *.
        destruct (guard_empty b3) eqn:He.
        2: { (* the then branch is empty *)
          destruct (guard_empty b2) eqn:He2; try contradiction.
          apply guard_empty_const in He2; subst b2.
          apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst; inversion Ht; subst.
          match goal with
          | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) Bool |- _ =>
            destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
              as [w [Ew Tw]]
          end.
          apply data_type_Bool_inv in Tw; destruct Tw as [c Hc]; subst w.
          edestruct (IHb3 sc ext) as [IHl IHr];
            try exact Henv; try exact Hin; try exact Er; try eassumption; try tauto.
          split; intros u Hu; simpl.
          - rewrite (eval_hoist _ cenv ext env y z d u b1) by tauto; rewrite Ew; simpl.
            destruct c; [reflexivity|exact (IHl u Hu)].
          - rewrite Ew; simpl.
            destruct c; [reflexivity|exact (IHr u Hu)]. }
        apply guard_empty_const in He; subst b3.
        apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
        inversion H; subst; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) Bool |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        apply data_type_Bool_inv in Tw; destruct Tw as [c Hc]; subst w.
        edestruct (IHb2 sc ext) as [IHl IHr];
          try exact Henv; try exact Hin; try exact Er; try eassumption; try tauto.
        split; intros u Hu; simpl.
        + rewrite (eval_hoist _ cenv ext env y z d u b1) by tauto; rewrite Ew; simpl.
          destruct c; [exact (IHl u Hu)|reflexivity].
        + rewrite Ew; simpl.
          destruct c; [exact (IHr u Hu)|reflexivity].
      - (* either *)
        rewrite !in_app_iff in *.
        inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) _ |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        destruct (guard_empty b3) eqn:He3.
        + apply guard_empty_const in He3; subst b3.
          apply in_app_iff in H; destruct H as [H|H].
          * (* the either that moves *)
            destruct (guard_outer y sc b1) eqn:Ho; [ |contradiction].
            destruct H as [H|H]; [ |contradiction].
            inversion H; subst.
            assert (Er': nnrc_core_eval brand_relation_brands cenv (ext ++ (y,d)::env)
                                        (nnrc_to_nnrc_base e) = Some r)
              by (rewrite (guard_outer_eval _ cenv y sc ext env d e Hl Ho); exact Er).
            split; intros u Hu; subst r; simpl; rewrite Er'; [ |reflexivity].
            apply eval_hoist_rename; trivial; try tauto.
            -- rewrite Hl; exact Hz.
            -- apply (hoist_fresh_below v); tauto.
          * apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
            inversion H; subst.
            destruct (data_type_Either_inv Tw) as [[w' [? Tw']]|[w' [? Tw']]]; subst w.
            -- match goal with
               | Hw' : data_type w' ?t |- _ =>
                 assert (Henv': bindings_type (((v,w')::ext) ++ (y,d)::env) ((v,t)::τenv))
                   by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
               end.
               edestruct (IHb2 ((v,GuardUnknown)::sc) ((v,w')::ext)) as [IHl IHr];
                 try exact Henv'; try exact Hin; try exact Er; try eassumption;
                 simpl; try tauto; try (f_equal; exact Hl).
               ++ apply (hoist_fresh_below v); tauto.
               ++ split; intros u Hu; simpl.
                  ** rewrite (eval_hoist _ cenv ext env y z d u b1) by tauto; rewrite Ew.
                     exact (IHl u Hu).
                  ** rewrite Ew; exact (IHr u Hu).
            -- split; intros u Hu; simpl.
               ++ rewrite (eval_hoist _ cenv ext env y z d u b1) by tauto; rewrite Ew; reflexivity.
               ++ rewrite Ew; reflexivity.
        + destruct (guard_empty b2) eqn:He2; try contradiction.
          apply guard_empty_const in He2; subst b2.
          apply in_map_iff in H; destruct H as [[[e0 xr0] b0] [H Hin]].
          inversion H; subst.
          destruct (data_type_Either_inv Tw) as [[w' [? Tw']]|[w' [? Tw']]]; subst w.
          * split; intros u Hu; simpl.
            -- rewrite (eval_hoist _ cenv ext env y z d u b1) by tauto; rewrite Ew; reflexivity.
            -- rewrite Ew; reflexivity.
          * match goal with
            | Hw' : data_type w' ?t |- _ =>
              assert (Henv': bindings_type (((v0,w')::ext) ++ (y,d)::env) ((v0,t)::τenv))
                by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
            end.
            edestruct (IHb3 ((v0,GuardUnknown)::sc) ((v0,w')::ext)) as [IHl IHr];
              try exact Henv'; try exact Hin; try exact Er; try eassumption;
              simpl; try tauto; try (f_equal; exact Hl).
            -- apply (hoist_fresh_below v0); tauto.
            -- split; intros u Hu; simpl.
               ++ rewrite (eval_hoist _ cenv ext env y z d u b1) by tauto; rewrite Ew.
                  exact (IHl u Hu).
               ++ rewrite Ew; exact (IHr u Hu).
    Qed.

    (* ♯flatten({ C[either e (left x => b') (right _ => {})] | y ∈ t })
         ⇒ either e (left z => ♯flatten({ C[b'[z/x]] | y ∈ t })) (right _ => {}) *)
    Lemma tnnrc_flatten_for_hoist_arrow (y z xr:var) (t b e b1:nnrc) :
      z <> y ->
      ~ In z (nnrc_free_vars t) ->
      ~ In z (nnrc_free_vars b) -> ~ In z (nnrc_bound_vars b) ->
      In (e, xr, b1) (hoist_walk y z nil b) ->
      tnnrc_rewrites_to
        (NNRCUnop OpFlatten (NNRCFor y t b))
        (NNRCEither e z (NNRCUnop OpFlatten (NNRCFor y t b1)) xr (NNRCConst (dcoll nil))).
    Proof.
      intros Hy Hzt Hzf Hzb Hin τcenv τenv τout Ht.
      unfold nnrc_type in Ht; simpl in Ht.
      inversion Ht; clear Ht; subst.
      match goal with H: nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _ => inversion H; clear H; subst end.
      match goal with
      | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base t) (Coll ?t1),
        H2: nnrc_core_type _ _ (nnrc_to_nnrc_base b) _ |- _ =>
        rename H1 into Tt; rename H2 into Tb; rename t1 into τe
      end.
      destruct (hoist_walk_type τcenv y z τe τenv b nil nil e xr b1 _
                  eq_refl Hy (fun x => x) Hzf Hzb Hin Tb) as [τl [τr [Te Tb1]]].
      split.
      - unfold nnrc_type; simpl.
        econstructor; [exact Te| | ].
        + econstructor; [eassumption| ].
          econstructor; [ |exact Tb1].
          apply (@nnrc_type_remove_free_env _ τcenv nil z τl τenv t _ Hzt); exact Tt.
        + match goal with H: unary_op_type OpFlatten _ _ |- _ => inversion H; subst end.
          constructor; apply dtcoll; apply Forall_nil.
      - intros cenv env Hcenv Henv.
        unfold nnrc_eval.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tt)
          as [dt [Et Dt]].
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Te)
          as [r [Er Dr]].
        destruct (data_type_Col_inv Dt) as [l ?]; subst dt.
        assert (Hwalk: forall x, In x l -> _)
          by (intros x Hx;
              exact (hoist_walk_eval τcenv cenv y z x env b nil nil ((y,τe)::τenv) e xr b1 _ r
                       Hcenv (Forall2_cons (y,x) (y,τe) (conj eq_refl (dcoll_coll_in_inv Hx Dt)) Henv)
                       Tb eq_refl Hy (fun x => x) Hzf Hzb Hin Er)).
        simpl in Hwalk.
        rewrite flatten_for_leaf_eval, Et; simpl.
        rewrite Er.
        destruct (data_type_Either_inv Dr) as [[u [? _]]|[u [? _]]]; subst r.
        + symmetry.
          transitivity (flatten_for_iter brand_relation_brands cenv ((z,u)::env) y b1
                          (nnrc_core_eval brand_relation_brands cenv ((z,u)::env)
                                          (nnrc_to_nnrc_base t)));
            [apply flatten_for_leaf_eval| ].
          rewrite for_eval_not_free, Et by exact Hzt; simpl.
          f_equal.
          apply lift_flat_map_ext; intros x Hx.
          destruct (Hwalk x Hx) as [Hleft _].
          rewrite (Hleft u eq_refl); reflexivity.
        + rewrite lift_flat_map_empty; [reflexivity| ].
          intros x Hx.
          destruct (Hwalk x Hx) as [_ Hright].
          rewrite (Hright u eq_refl); reflexivity.
    Qed.

    Lemma tfor_hoist_lookup_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tfor_hoist_lookup_fun e).
    Proof.
      destruct e as [ | | | |u e | | | | | ]; try reflexivity.
      destruct u; try reflexivity.
      destruct e as [ | | | | | |y t b | | | ]; try reflexivity.
      unfold tfor_hoist_lookup_fun.
      match goal with |- context [if ?c then _ else _] => destruct c end; try reflexivity.
      match goal with
      | |- context [fresh_var ?p ?l] =>
        pose proof (fresh_var_fresh p l) as Hfresh; set (z := fresh_var p l) in *
      end.
      clearbody z.
      destruct (hoist_pick y z (hoist_walk y z nil b)) as [[[[e0 xr] b1] [[s k] b']]| ] eqn:Hp;
        try reflexivity.
      apply hoist_pick_some in Hp; destruct Hp as [Hin Hw].
      unfold nnrc_vars in Hfresh; simpl in Hfresh.
      rewrite !in_app_iff in Hfresh; simpl in Hfresh; rewrite !in_app_iff in Hfresh.
      assert (Hy: y <> z) by (intros Hyz; apply Hfresh; right; left; exact Hyz).
      etransitivity.
      - apply (tnnrc_flatten_for_hoist_arrow y z xr t b e0 b1); trivial; try tauto; try congruence.
        apply (hoist_fresh_below y); tauto.
      - apply tproper_NNRCEither; try reflexivity.
        etransitivity; [apply tnnrc_flatten_for_guard_lookup_arrow; exact Hw| ].
        apply tnnrc_flatten_for_lookup_under_arrow.
    Qed.
  End typing.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Let empty := NNRCConst (dcoll nil).
    Let column_of (x:var) (s:string) : nnrc := NNRCUnop (OpDot s) (NNRCVar x).
    Let left_of (e:nnrc) (x:var) (e1:nnrc) : nnrc := NNRCEither e x e1 "teitherR$1" empty.
    Let equal_vars (x z:var) : nnrc := NNRCBinop OpEqual (NNRCVar x) (NNRCVar z).

    (* the loop over the orders of TPC-H q03, with the names of the plan:
       [custkey] is what is between the test on the segment of the customer
       and the body. *)
    Let orders (bag:nnrc) (inner:nnrc) : nnrc :=
      NNRCUnop OpFlatten
        (NNRCFor "tmap$1" bag
           (left_of (column_of "tmap$1" "orders.o_orderdate") "teitherL$2"
              (NNRCIf (NNRCBinop OpLt (NNRCVar "teitherL$2") (NNRCConst (dnat 19950315%Z)))
                 (left_of (column_of "tmap$2" "customer.c_mktsegment") "teitherL$2"
                    (NNRCIf (NNRCBinop OpEqual (NNRCVar "teitherL$2")
                                       (NNRCConst (dstring "BUILDING")))
                       inner empty))
                 empty))).
    Let lookup_orders : nnrc :=
      NNRCBinop (OpBagLookup "orders.o_custkey") (NNRCGetConstant "orders")
                (NNRCUnop OpLeft (NNRCVar "hoist$0")).
    Let custkey : nnrc := column_of "tmap$2" "customer.c_custkey".
    Let test (body:nnrc) : nnrc :=
      left_of (column_of "tmap$1" "orders.o_custkey") "teitherL$1"
        (NNRCIf (equal_vars "teitherL$2" "teitherL$1") body empty).
    Let body : nnrc :=
      NNRCUnop OpBag (NNRCBinop OpRecConcat (NNRCVar "tmap$1") (NNRCVar "tmap$2")).
    Let body_key (x:var) : nnrc :=
      NNRCUnop OpBag (NNRCBinop OpRecConcat (NNRCVar "tmap$1") (NNRCUnop (OpRec "k") (NNRCVar x))).

    Example tfor_hoist_lookup_q03_orders :
      tfor_hoist_lookup_fun
        (orders (NNRCGetConstant "orders") (left_of custkey "teitherL$2" (test body)))
      = left_of custkey "hoist$0"
          (orders lookup_orders
             (left_of (column_of "tmap$1" "orders.o_custkey") "teitherL$1" body)).
    Proof. reflexivity. Qed.

    (* the body reads the variable of the either that moves *)
    Example tfor_hoist_lookup_body_key :
      tfor_hoist_lookup_fun
        (orders (NNRCGetConstant "orders")
                (left_of custkey "teitherL$2" (test (body_key "teitherL$2"))))
      = left_of custkey "hoist$0"
          (orders lookup_orders
             (left_of (column_of "tmap$1" "orders.o_custkey") "teitherL$1"
                      (body_key "hoist$0"))).
    Proof. reflexivity. Qed.

    (* the value matched depends on the element *)
    Example tfor_hoist_lookup_inner_value :
      let e := orders (NNRCGetConstant "orders")
                 (left_of (column_of "tmap$1" "orders.o_clerk") "teitherL$2" (test body)) in
      tfor_hoist_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* the variable is bound again between the either and the test *)
    Example tfor_hoist_lookup_rebound :
      let e := orders (NNRCGetConstant "orders")
                 (left_of custkey "teitherL$2"
                    (left_of (column_of "tmap$1" "orders.o_clerk") "teitherL$2" (test body))) in
      tfor_hoist_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* the loop also compares a column of the order to a constant: the value
       looked up is still the key of the customer *)
    Example tfor_hoist_lookup_constant :
      let priority e :=
          left_of (column_of "tmap$1" "orders.o_orderpriority") "f"
            (NNRCIf (NNRCBinop OpEqual (NNRCVar "f") (NNRCConst (dstring "R"))) e empty) in
      tfor_hoist_lookup_fun
        (orders (NNRCGetConstant "orders")
                (priority (left_of custkey "teitherL$2" (test body))))
      = left_of custkey "hoist$0"
          (orders lookup_orders
             (priority (left_of (column_of "tmap$1" "orders.o_custkey") "teitherL$1" body))).
    Proof. reflexivity. Qed.

    (* the loop is already over the lookup of a constant, as in TPC-H q10: the
       key of the customer is looked up below it *)
    Example tfor_hoist_lookup_under_constant :
      let priority bag :=
          NNRCBinop (OpBagLookup "orders.o_orderpriority") bag
                    (NNRCUnop OpLeft (NNRCConst (dstring "R"))) in
      tfor_hoist_lookup_fun
        (orders (priority (NNRCGetConstant "orders")) (left_of custkey "teitherL$2" (test body)))
      = left_of custkey "hoist$0"
          (orders (priority lookup_orders)
             (left_of (column_of "tmap$1" "orders.o_custkey") "teitherL$1" body)).
    Proof. reflexivity. Qed.

    (* the loops where a key with a free variable is found without a move are
       left to the lookup without a move *)
    Example tfor_hoist_lookup_guard :
      let e := NNRCUnop OpFlatten
                 (NNRCFor "tmap$1" (NNRCGetConstant "orders")
                    (left_of (column_of "tmap$1" "orders.o_custkey") "teitherL$1"
                       (NNRCIf (equal_vars "teitherL$2" "teitherL$1") body empty))) in
      tfor_guard_lookup_fun e <> e /\ tfor_hoist_lookup_fun e = e.
    Proof. split; [discriminate|reflexivity]. Qed.
  End examples.

End NNRCHoistLookup.
