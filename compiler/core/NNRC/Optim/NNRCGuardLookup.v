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

(** A flattened loop whose body tests, below lets and other guards, that a
    field of the element equals a value computed outside of the loop: the
    loop is over the elements that a lookup finds.

    The field can be a value or NULL (a left or a right value). The test is
    then an either on the field, whose right branch is the empty bag, and
    below it an equality between the contents of two such values. *)

Require Import String.
Require Import List.
Require Import EquivDec.
Require Import Lia.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import NNRCRewriteUtil.
Require Import NNRCRewrite.
Require Import TNNRCRewrite.

Section NNRCGuardLookup.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** The variables bound between the loop and the current expression,
        innermost first, each with the field of the element that it is known
        to hold, if any. *)
    Definition guard_scope := list (var * option string).

    (** The field of the element [y] that [e] reads, if any. *)
    Definition guard_field (y:var) (sc:guard_scope) (e:nnrc) : option string :=
      match e with
      | NNRCUnop (OpDot s) (NNRCVar x) => if string_dec x y then Some s else None
      | NNRCVar x =>
        match lookup string_dec sc x with
        | Some (Some s) => Some s
        | _ => None
        end
      | _ => None
      end.

    (** No free variable of [e] is the element or bound below the loop. *)
    Definition guard_outer (y:var) (sc:guard_scope) (e:nnrc) : bool :=
      forallb (fun x => if in_dec string_dec x (y :: map fst sc) then false else true)
              (nnrc_free_vars e).

    (** The field and the value looked up for the equality of [e1] and [e2]:
        either [e1] is the field, or it is the content of the field, which is
        known to be a left value ([lefts]). *)
    Definition guard_key (y:var) (sc:guard_scope) (lefts:list string) (e1 e2:nnrc)
      : option (string * nnrc) :=
      if guard_outer y sc e2
      then
        match guard_field y sc e1 with
        | Some s => Some (s, e2)
        | None =>
          match e1 with
          | NNRCEither e xl (NNRCVar xl') xr (NNRCVar xr') =>
            if string_dec xl xl'
            then if string_dec xr xr'
                 then match guard_field y sc e with
                      | Some s =>
                        if in_dec string_dec s lefts
                        then Some (s, NNRCUnop OpLeft e2)
                        else None
                      | None => None
                      end
                 else None
            else None
          | _ => None
          end
        end
      else None.

    (** The same for a condition, in the two orientations. *)
    Definition guard_cond_key (y:var) (sc:guard_scope) (lefts:list string) (c:nnrc)
      : option (string * nnrc) :=
      match c with
      | NNRCBinop OpEqual e1 e2 =>
        match guard_key y sc lefts e1 e2 with
        | Some k => Some k
        | None => guard_key y sc lefts e2 e1
        end
      | _ => None
      end.

    (** The first equality found going down the lets and the guards of [b]:
        the field, the value to look up, and [b] without the test. *)
    Fixpoint guard_walk (y:var) (sc:guard_scope) (lefts:list string) (b:nnrc)
      : option (string * nnrc * nnrc) :=
      match b with
      | NNRCLet x e b1 =>
        if string_dec x y then None
        else
          match guard_walk y ((x, guard_field y sc e)::sc) lefts b1 with
          | Some (s, k, b1') => Some (s, k, NNRCLet x e b1')
          | None => None
          end
      | NNRCIf c b1 (NNRCConst (dcoll nil)) =>
        match guard_cond_key y sc lefts c with
        | Some (s, k) => Some (s, k, b1)
        | None =>
          match guard_walk y sc lefts b1 with
          | Some (s, k, b1') => Some (s, k, NNRCIf c b1' (NNRCConst (dcoll nil)))
          | None => None
          end
        end
      | NNRCEither e xl b1 xr (NNRCConst (dcoll nil)) =>
        if string_dec xl y then None
        else
          match guard_walk y ((xl, None)::sc)
                           (match guard_field y sc e with
                            | Some s => s::lefts
                            | None => lefts
                            end) b1 with
          | Some (s, k, b1') =>
            Some (s, k, NNRCEither e xl b1' xr (NNRCConst (dcoll nil)))
          | None => None
          end
      | _ => None
      end.

    Definition tfor_guard_lookup_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCUnop OpFlatten (NNRCFor y b e1) =>
        match guard_walk y nil nil e1 with
        | Some (s, k, e1') =>
          NNRCUnop OpFlatten (NNRCFor y (NNRCBinop (OpBagLookup s) b k) e1')
        | None => e
        end
      | _ => e
      end.

    (** ** Size *)

    Lemma guard_key_size (y:var) (sc:guard_scope) lefts e1 e2 s k :
      guard_key y sc lefts e1 e2 = Some (s, k) ->
      nnrc_size k < nnrc_size e1 + nnrc_size e2.
    Proof.
      unfold guard_key; intros H.
      pose proof (nnrc_size_nzero e1).
      destruct (guard_outer y sc e2); try discriminate.
      destruct (guard_field y sc e1).
      - inversion H; subst; lia.
      - destruct e1; try discriminate.
        destruct e1_2; try discriminate.
        destruct e1_3; try discriminate.
        repeat match goal with
               | H: context [string_dec ?a ?b] |- _ => destruct (string_dec a b); try discriminate
               end.
        destruct (guard_field y sc e1_1); try discriminate.
        destruct (in_dec string_dec s0 lefts); try discriminate.
        inversion H; subst; simpl; lia.
    Qed.

    Lemma guard_cond_key_size (y:var) (sc:guard_scope) lefts c s k :
      guard_cond_key y sc lefts c = Some (s, k) ->
      nnrc_size k < nnrc_size c.
    Proof.
      unfold guard_cond_key; intros H.
      destruct c; try discriminate.
      destruct b; try discriminate.
      destruct (guard_key y sc lefts c1 c2) as [[s' k']| ] eqn:Hk.
      - inversion H; subst; apply guard_key_size in Hk; simpl; lia.
      - apply guard_key_size in H; simpl; lia.
    Qed.

    Lemma guard_walk_size (y:var) b : forall sc lefts s k b',
      guard_walk y sc lefts b = Some (s, k, b') ->
      nnrc_size k + nnrc_size b' + 1 < nnrc_size b.
    Proof.
      induction b; intros sc lefts fld k b' H; simpl in H; try discriminate.
      - destruct (string_dec v y); try discriminate.
        destruct (guard_walk y _ lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
        inversion H; subst; apply IHb2 in Hw; simpl; lia.
      - destruct b3; try discriminate.
        destruct d; try discriminate.
        destruct l; try discriminate.
        destruct (guard_cond_key y sc lefts b1) as [[s' k']| ] eqn:Hk.
        + inversion H; subst; apply guard_cond_key_size in Hk; simpl; lia.
        + destruct (guard_walk y sc lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst; apply IHb2 in Hw; simpl; lia.
      - destruct b3; try discriminate.
        destruct d; try discriminate.
        destruct l; try discriminate.
        destruct (string_dec v y); try discriminate.
        match type of H with
          context [guard_walk ?a ?b ?c ?d] =>
          destruct (guard_walk a b c d) as [[[s' k'] b'']| ] eqn:Hw; try discriminate
        end.
        inversion H; subst; apply IHb2 in Hw; simpl; lia.
    Qed.

    (** The rewrite decreases the size whenever it applies, so that the
        optimizer keeps it. *)
    Lemma tfor_guard_lookup_fun_size e :
      tfor_guard_lookup_fun e = e \/ nnrc_size (tfor_guard_lookup_fun e) < nnrc_size e.
    Proof.
      destruct e; auto.
      destruct u; auto.
      destruct e; auto.
      unfold tfor_guard_lookup_fun.
      destruct (guard_walk v nil nil e2) as [[[s k] b']| ] eqn:Hw; auto.
      right; apply guard_walk_size in Hw; simpl; lia.
    Qed.

    (** ** Evaluation *)

    Definition data_field (s:string) (d:data) : option data :=
      match d with
      | drec r => edot r s
      | _ => None
      end.

    Lemma lookup_test_data_field s v d :
      lookup_test s v d
      = lift (fun x => if data_eq_dec x v then true else false) (data_field s d).
    Proof.
      destruct d; reflexivity.
    Qed.

    (** What is known of the variables bound below the loop, for the element
        [d]. *)
    Definition scope_holds (sc:guard_scope) (env:bindings) (d:data) : Prop :=
      forall x s, lookup string_dec sc x = Some (Some s) ->
                  lookup equiv_dec env x = data_field s d.

    Definition lefts_hold (lefts:list string) (d:data) : Prop :=
      forall s, In s lefts -> exists w, data_field s d = Some (dleft w).

    Lemma scope_holds_cons sc env d x o w :
      scope_holds sc env d ->
      (forall s, o = Some s -> data_field s d = Some w) ->
      scope_holds ((x,o)::sc) ((x,w)::env) d.
    Proof.
      intros Hsc Ho z s; simpl.
      destruct (string_dec z x); destruct (equiv_dec z x);
        unfold Equivalence.equiv, complement in *; try congruence.
      - intros H; inversion H; subst.
        symmetry; auto.
      - apply Hsc.
    Qed.

    Lemma guard_field_eval h cenv (y:var) (sc:guard_scope) env d e s :
      scope_holds sc env d ->
      lookup equiv_dec env y = Some d ->
      guard_field y sc e = Some s ->
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e) = data_field s d.
    Proof.
      intros Hsc Hy H.
      destruct e; simpl in H; try discriminate.
      - destruct (lookup string_dec sc v) as [[s'| ]| ] eqn:Hl; try discriminate.
        inversion H; subst.
        simpl; apply Hsc; exact Hl.
      - destruct u; try discriminate.
        destruct e; try discriminate.
        destruct (string_dec v y); try discriminate.
        inversion H; subst.
        simpl; rewrite Hy; reflexivity.
    Qed.

    Lemma guard_outer_not_in (y:var) (sc:guard_scope) e x :
      guard_outer y sc e = true ->
      In x (y :: map fst sc) -> ~ In x (nnrc_free_vars e).
    Proof.
      unfold guard_outer; intros H Hin Hx.
      rewrite forallb_forall in H; specialize (H x Hx).
      destruct (in_dec string_dec x (y :: map fst sc)); [discriminate|contradiction].
    Qed.

    Lemma eval_not_free_app h cenv (l env:bindings) e :
      (forall x, In x (map fst l) -> ~ In x (nnrc_free_vars e)) ->
      @nnrc_core_eval _ h cenv (l ++ env) (nnrc_to_nnrc_base e)
      = @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e).
    Proof.
      induction l as [|[x d] l IHl]; simpl; intros H; trivial.
      rewrite for_eval_not_free by auto.
      apply IHl; auto.
    Qed.

    Lemma guard_outer_eval h cenv (y:var) (sc:guard_scope) (l env:bindings) d e :
      map fst l = map fst sc ->
      guard_outer y sc e = true ->
      @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e)
      = @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e).
    Proof.
      intros Hl Ho.
      rewrite eval_not_free_app.
      - apply for_eval_not_free.
        apply (guard_outer_not_in y sc); simpl; auto.
      - intros x Hx; apply (guard_outer_not_in y sc); trivial.
        rewrite Hl in Hx; simpl; auto.
    Qed.

    Lemma lookup_app_nin {A} (l env:list (var*A)) (y:var) d :
      ~ In y (map fst l) ->
      lookup equiv_dec (l ++ (y,d)::env) y = Some d.
    Proof.
      induction l as [|[x w] l IHl]; simpl; intros H.
      - destruct (equiv_dec y y); unfold Equivalence.equiv, complement in *; congruence.
      - destruct (equiv_dec y x); unfold Equivalence.equiv in *;
          [subst; tauto|apply IHl; tauto].
    Qed.

    Lemma lookup_app_scope {A} (sc:guard_scope) (l env:list (var*A)) (y:var) d :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      lookup equiv_dec (l ++ (y,d)::env) y = Some d.
    Proof.
      intros Hl Hy; apply lookup_app_nin; rewrite Hl; exact Hy.
    Qed.

    Lemma guard_key_eval h cenv (y:var) (sc:guard_scope) lefts (l env:bindings) d e1 e2 s k kv c :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_holds sc (l ++ (y,d)::env) d ->
      lefts_hold lefts d ->
      guard_key y sc lefts e1 e2 = Some (s, k) ->
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base k) = Some kv ->
      lookup_test s kv d = Some c ->
      exists d1 d2,
        @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e1) = Some d1
        /\ @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e2) = Some d2
        /\ (d1 = d2 <-> c = true).
    Proof.
      intros Hl Hy Hsc Hlefts Hk Hkv Hc.
      assert (Hyd: lookup equiv_dec (l ++ (y,d)::env) y = Some d)
        by (exact (lookup_app_scope _ _ _ _ _ Hl Hy)).
      rewrite lookup_test_data_field in Hc.
      unfold guard_key in Hk.
      destruct (guard_outer y sc e2) eqn:Ho; try discriminate.
      rewrite (guard_outer_eval h cenv y sc l env d e2 Hl Ho).
      destruct (guard_field y sc e1) as [s1| ] eqn:Hf.
      - inversion Hk; subst.
        rewrite (guard_field_eval h cenv _ _ _ _ _ _ Hsc Hyd Hf).
        destruct (data_field s d) as [w| ]; try discriminate.
        exists w; exists kv; repeat split; trivial;
          simpl in Hc; destruct (data_eq_dec w kv); inversion Hc; intros; congruence.
      - clear Hf.
        destruct e1 as [ | | | | | | | |e xl el xr er| ]; try discriminate.
        destruct el as [ |xl'| | | | | | | | ]; try discriminate.
        destruct er as [ |xr'| | | | | | | | ]; try discriminate.
        destruct (string_dec xl xl'); try discriminate; subst xl'.
        destruct (string_dec xr xr'); try discriminate; subst xr'.
        destruct (guard_field y sc e) as [s1| ] eqn:Hf; try discriminate.
        destruct (in_dec string_dec s1 lefts) as [Hin| ]; try discriminate.
        inversion Hk; subst.
        destruct (Hlefts _ Hin) as [w Hw].
        simpl in Hkv.
        destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e2)) as [rv| ];
          simpl in Hkv; try discriminate.
        inversion Hkv; subst.
        exists w; exists rv; repeat split; trivial.
        + simpl.
          rewrite (guard_field_eval h cenv _ _ _ _ _ _ Hsc Hyd Hf), Hw.
          match goal with |- (if ?c then _ else _) = _ => destruct c; congruence end.
        + rewrite Hw in Hc; simpl in Hc.
          destruct (data_eq_dec w rv); inversion Hc; intros; congruence.
        + rewrite Hw in Hc; simpl in Hc.
          destruct (data_eq_dec w rv); inversion Hc; intros; congruence.
    Qed.

    Lemma guard_cond_key_eval h cenv (y:var) (sc:guard_scope) lefts (l env:bindings) d e s k kv c :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_holds sc (l ++ (y,d)::env) d ->
      lefts_hold lefts d ->
      guard_cond_key y sc lefts e = Some (s, k) ->
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base k) = Some kv ->
      lookup_test s kv d = Some c ->
      @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e) = Some (dbool c).
    Proof.
      intros Hl Hy Hsc Hlefts Hk Hkv Hc.
      unfold guard_cond_key in Hk.
      destruct e as [ | | |o e1 e2| | | | | | ]; try discriminate.
      destruct o; try discriminate.
      destruct (guard_key y sc lefts e1 e2) as [[s1 k1]| ] eqn:Hk1.
      - inversion Hk; subst.
        destruct (guard_key_eval h cenv _ _ _ _ _ _ _ _ _ _ _ _ Hl Hy Hsc Hlefts Hk1 Hkv Hc)
          as [d1 [d2 [E1 [E2 E]]]].
        simpl; rewrite E1, E2; simpl; unfold unbdata.
        destruct c;
          [assert (d1 = d2) by (apply E; trivial)
          |assert (d1 <> d2) by (intros Q; apply E in Q; discriminate)];
          destruct (data_eq_dec d1 d2); congruence.
      - destruct (guard_key_eval h cenv _ _ _ _ _ _ _ _ _ _ _ _ Hl Hy Hsc Hlefts Hk Hkv Hc)
          as [d1 [d2 [E1 [E2 E]]]].
        simpl; rewrite E1, E2; simpl; unfold unbdata.
        destruct c;
          [assert (d1 = d2) by (apply E; trivial)
          |assert (d1 <> d2) by (intros Q; apply E in Q; discriminate)];
          destruct (data_eq_dec d2 d1); congruence.
    Qed.
  End rewrite.

  (** ** Typing *)
  Section typing.
    Context {m:basic_model}.

    Definition type_field (s:string) (τ₁ σ:rtype) : Prop :=
      exists κ τr pf, τ₁ = Rec κ τr pf /\ tdot τr s = Some σ.

    Definition scope_types (sc:guard_scope) (τenv:tbindings) (τ₁:rtype) : Prop :=
      forall x s σ, lookup string_dec sc x = Some (Some s) ->
                    lookup equiv_dec τenv x = Some σ ->
                    type_field s τ₁ σ.

    Lemma scope_types_cons sc τenv τ₁ x o σ :
      scope_types sc τenv τ₁ ->
      (forall s, o = Some s -> type_field s τ₁ σ) ->
      scope_types ((x,o)::sc) ((x,σ)::τenv) τ₁.
    Proof.
      intros Hsc Ho z s ρ; simpl.
      destruct (string_dec z x); destruct (equiv_dec z x);
        unfold Equivalence.equiv, complement in *; try congruence.
      - intros H1 H2; inversion H1; inversion H2; subst; auto.
      - apply Hsc.
    Qed.

    Lemma guard_field_type τcenv (y:var) (sc:guard_scope) τenv τ₁ e s σ :
      scope_types sc τenv τ₁ ->
      lookup equiv_dec τenv y = Some τ₁ ->
      guard_field y sc e = Some s ->
      nnrc_type τcenv τenv e σ ->
      type_field s τ₁ σ.
    Proof.
      intros Hsc Hy H Ht.
      unfold nnrc_type in Ht.
      destruct e; simpl in H; try discriminate.
      - destruct (lookup string_dec sc v) as [[s'| ]| ] eqn:Hl; try discriminate.
        inversion H; subst.
        simpl in Ht; inversion Ht; subst.
        eapply Hsc; eauto.
      - destruct u; try discriminate.
        destruct e; try discriminate.
        destruct (string_dec v y); try discriminate.
        inversion H; subst.
        simpl in Ht; inversion Ht; subst.
        match goal with H: nnrc_core_type _ _ (NNRCVar _) _ |- _ => inversion H; subst end.
        match goal with H: unary_op_type (OpDot _) _ _ |- _ => inversion H; subst end.
        match goal with
        | H: lookup _ _ _ = Some (Rec ?k ?t ?pf) |- _ => exists k; exists t; exists pf
        end.
        split; [congruence|assumption].
    Qed.

    Lemma type_not_free_app τcenv (l τenv:tbindings) e σ :
      (forall x, In x (map fst l) -> ~ In x (nnrc_free_vars e)) ->
      nnrc_type τcenv (l ++ τenv) e σ ->
      nnrc_type τcenv τenv e σ.
    Proof.
      induction l as [|[x τ] l IHl]; simpl; intros H Ht; trivial.
      apply IHl; auto.
      apply (@nnrc_type_remove_free_env _ τcenv nil x τ (l ++ τenv) e σ); auto.
    Qed.

    Lemma guard_outer_type τcenv (y:var) (sc:guard_scope) (l τenv:tbindings) τ₁ e σ :
      map fst l = map fst sc ->
      guard_outer y sc e = true ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) e σ ->
      nnrc_type τcenv τenv e σ.
    Proof.
      intros Hl Ho Ht.
      apply (type_not_free_app τcenv (l ++ (y,τ₁)::nil)).
      - intros x Hx; apply (guard_outer_not_in y sc); trivial.
        rewrite map_app, in_app_iff, Hl in Hx; simpl in *; tauto.
      - rewrite <- app_assoc; exact Ht.
    Qed.

    Lemma guard_key_type τcenv (y:var) (sc:guard_scope) lefts (l τenv:tbindings) τ₁ e1 e2 s k σ :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_types sc (l ++ (y,τ₁)::τenv) τ₁ ->
      guard_key y sc lefts e1 e2 = Some (s, k) ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) e1 σ ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) e2 σ ->
      exists ρ, type_field s τ₁ ρ /\ nnrc_type τcenv τenv k ρ.
    Proof.
      intros Hl Hy Hsc Hk Ht1 Ht2.
      assert (Hyd: lookup equiv_dec (l ++ (y,τ₁)::τenv) y = Some τ₁)
        by (exact (lookup_app_scope _ _ _ _ _ Hl Hy)).
      unfold guard_key in Hk.
      destruct (guard_outer y sc e2) eqn:Ho; try discriminate.
      apply (guard_outer_type _ _ _ _ _ _ _ _ Hl Ho) in Ht2.
      destruct (guard_field y sc e1) as [s1| ] eqn:Hf.
      - inversion Hk; subst.
        exists σ; split; trivial.
        eapply guard_field_type; eauto.
      - clear Hf.
        destruct e1 as [ | | | | | | | |e xl el xr er| ]; try discriminate.
        destruct el as [ |xl'| | | | | | | | ]; try discriminate.
        destruct er as [ |xr'| | | | | | | | ]; try discriminate.
        destruct (string_dec xl xl'); try discriminate; subst xl'.
        destruct (string_dec xr xr'); try discriminate; subst xr'.
        destruct (guard_field y sc e) as [s1| ] eqn:Hf; try discriminate.
        destruct (in_dec string_dec s1 lefts) as [Hin| ]; try discriminate.
        inversion Hk; subst.
        unfold nnrc_type in Ht1; simpl in Ht1; inversion Ht1; subst.
        repeat match goal with
               | H: nnrc_core_type _ _ (NNRCVar _) _ |- _ => inversion H; clear H; subst
               end.
        simpl in *.
        repeat match goal with
               | H: (if ?c then Some _ else _) = Some _ |- _ =>
                 destruct c; [inversion H; clear H; subst|congruence]
               end.
        eexists; split.
        + eapply guard_field_type; eauto.
        + unfold nnrc_type; simpl.
          econstructor; [apply type_OpLeft|exact Ht2].
    Qed.

    Lemma guard_cond_key_type τcenv (y:var) (sc:guard_scope) lefts (l τenv:tbindings) τ₁ c s k :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_types sc (l ++ (y,τ₁)::τenv) τ₁ ->
      guard_cond_key y sc lefts c = Some (s, k) ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) c Bool ->
      exists ρ, type_field s τ₁ ρ /\ nnrc_type τcenv τenv k ρ.
    Proof.
      intros Hl Hy Hsc Hk Ht.
      unfold guard_cond_key in Hk.
      destruct c as [ | | |o e1 e2| | | | | | ]; try discriminate.
      destruct o; try discriminate.
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with H: binary_op_type OpEqual _ _ _ |- _ => inversion H; subst end.
      destruct (guard_key y sc lefts e1 e2) as [[s1 k1]| ] eqn:Hk1.
      - inversion Hk; subst.
        eapply guard_key_type; eauto.
      - eapply guard_key_type; eauto.
    Qed.

    (** The new body has the type of the old one, and the value looked up has
        the type of the field outside of the loop. *)
    Lemma guard_walk_type τcenv (y:var) τ₁ (τenv:tbindings) b : forall (sc:guard_scope) lefts (ext:tbindings) s k b' τ,
      map fst ext = map fst sc ->
      ~ In y (map fst sc) ->
      scope_types sc (ext ++ (y,τ₁)::τenv) τ₁ ->
      guard_walk y sc lefts b = Some (s, k, b') ->
      nnrc_type τcenv (ext ++ (y,τ₁)::τenv) b τ ->
      nnrc_type τcenv (ext ++ (y,τ₁)::τenv) b' τ
      /\ exists ρ, type_field s τ₁ ρ /\ nnrc_type τcenv τenv k ρ.
    Proof.
      induction b; intros sc lefts ext fld k b' τ Hl Hy Hsc H Ht; simpl in H; try discriminate.
      - (* let *)
        destruct (string_dec v y); try discriminate.
        destruct (guard_walk y _ lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
        inversion H; subst.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ /\ ?Q =>
          cut (nnrc_type τcenv (((v,t)::ext) ++ (y,τ₁)::τenv) b'' τ /\ Q);
            [intros [Tb Tk]; split; [unfold nnrc_type; simpl; econstructor; eauto|exact Tk]
            |eapply IHb2; try exact Hw]
        end; trivial.
        + simpl; f_equal; exact Hl.
        + simpl; intuition.
        + simpl; apply scope_types_cons; trivial.
          intros s0 Hs0; eapply guard_field_type; eauto.
          exact (lookup_app_scope _ _ _ _ _ Hl Hy).
      - (* if *)
        destruct b3; try discriminate.
        destruct d; try discriminate.
        destruct l; try discriminate.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        destruct (guard_cond_key y sc lefts b1) as [[s' k']| ] eqn:Hk.
        + inversion H; subst; split; trivial.
          eapply guard_cond_key_type; eauto.
        + destruct (guard_walk y sc lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          destruct (IHb2 _ _ ext _ _ _ τ Hl Hy Hsc Hw) as [Tb Tk]; trivial.
          split; trivial.
          unfold nnrc_type; simpl; econstructor; eauto.
      - (* either *)
        destruct b3; try discriminate.
        destruct d; try discriminate.
        destruct l; try discriminate.
        destruct (string_dec v y); try discriminate.
        match type of H with
          context [guard_walk ?a ?b ?c ?d] =>
          destruct (guard_walk a b c d) as [[[s' k'] b'']| ] eqn:Hw; try discriminate
        end.
        inversion H; subst.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ ((v,?t)::_) (nnrc_to_nnrc_base b2) _ |- _ /\ ?Q =>
          cut (nnrc_type τcenv (((v,t)::ext) ++ (y,τ₁)::τenv) b'' τ /\ Q);
            [intros [Tb Tk]; split; [unfold nnrc_type; simpl; econstructor; eauto|exact Tk]
            |eapply IHb2; try exact Hw]
        end; trivial.
        + simpl; f_equal; exact Hl.
        + simpl; intuition.
        + simpl; apply scope_types_cons; trivial; discriminate.
    Qed.

    (** On an element that the lookup finds the two bodies are equal; on
        another element the old body is empty. *)
    Lemma guard_walk_eval τcenv cenv (y:var) d (env:bindings) b : forall (sc:guard_scope) lefts (ext:bindings) τenv s k b' τ kv,
      bindings_type cenv τcenv ->
      bindings_type (ext ++ (y,d)::env) τenv ->
      nnrc_type τcenv τenv b τ ->
      map fst ext = map fst sc ->
      ~ In y (map fst sc) ->
      scope_holds sc (ext ++ (y,d)::env) d ->
      lefts_hold lefts d ->
      guard_walk y sc lefts b = Some (s, k, b') ->
      @nnrc_core_eval _ brand_relation_brands cenv env (nnrc_to_nnrc_base k) = Some kv ->
      (lookup_test s kv d = Some true ->
       @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b)
       = @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b'))
      /\ (lookup_test s kv d = Some false ->
          @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b)
          = Some (dcoll nil)).
    Proof.
      induction b; intros sc lefts ext τenv fld k b' τ kv Hcenv Henv Ht Hl Hy Hsc Hlefts H Hkv;
        simpl in H; try discriminate.
      - (* let *)
        destruct (string_dec v y); try discriminate.
        destruct (guard_walk y _ lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
        inversion H; subst.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        simpl; rewrite Ew.
        match goal with
        | Hw' : data_type w ?t |- _ =>
          assert (Henv': bindings_type (((v,w)::ext) ++ (y,d)::env) ((v,t)::τenv))
            by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
        end.
        eapply (IHb2 _ _ ((v,w)::ext)); try exact Hw; try exact Hkv; try exact Hcenv;
          try exact Henv'; trivial.
        + eassumption.
        + simpl; f_equal; exact Hl.
        + simpl; intuition.
        + simpl; apply scope_holds_cons; trivial.
          intros s0 Hs0.
          rewrite <- Ew; symmetry; eapply guard_field_eval; eauto.
          exact (lookup_app_scope _ _ _ _ _ Hl Hy).
      - (* if *)
        destruct b3; try discriminate.
        destruct d0; try discriminate.
        destruct l; try discriminate.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        destruct (guard_cond_key y sc lefts b1) as [[s' k']| ] eqn:Hk.
        + inversion H; subst; split; intros Hc.
          * simpl.
            rewrite (guard_cond_key_eval _ cenv _ _ _ _ _ _ _ _ _ _ _ Hl Hy Hsc Hlefts Hk Hkv Hc).
            reflexivity.
          * simpl.
            rewrite (guard_cond_key_eval _ cenv _ _ _ _ _ _ _ _ _ _ _ Hl Hy Hsc Hlefts Hk Hkv Hc).
            reflexivity.
        + destruct (guard_walk y sc lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          match goal with
          | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) Bool |- _ =>
            destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
              as [w [Ew Tw]]
          end.
          apply data_type_Bool_inv in Tw; destruct Tw as [c Hc]; subst w.
          simpl; rewrite Ew; simpl.
          destruct c; [ |split; reflexivity].
          eapply IHb2; eauto.
      - (* either *)
        destruct b3; try discriminate.
        destruct d0; try discriminate.
        destruct l; try discriminate.
        destruct (string_dec v y); try discriminate.
        match type of H with
          context [guard_walk ?a ?b ?c ?d] =>
          destruct (guard_walk a b c d) as [[[s' k'] b'']| ] eqn:Hw; try discriminate
        end.
        inversion H; subst.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) _ |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        simpl; rewrite Ew.
        destruct (data_type_Either_inv Tw) as [[w' [? Tw']]|[w' [? Tw']]]; subst w;
          [ |split; reflexivity].
        match goal with
        | Hw' : data_type w' ?t |- _ =>
          assert (Henv': bindings_type (((v,w')::ext) ++ (y,d)::env) ((v,t)::τenv))
            by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
        end.
        eapply (IHb2 _ _ ((v,w')::ext)); try exact Hw; try exact Hkv; try exact Hcenv;
          try exact Henv'.
        + eassumption.
        + simpl; f_equal; exact Hl.
        + simpl; intuition.
        + simpl; apply scope_holds_cons; trivial; discriminate.
        + destruct (guard_field y sc b1) as [s0| ] eqn:Hf; trivial.
          intros s1 [Hs1|Hs1]; [subst s1|apply Hlefts; exact Hs1].
          exists w'.
          rewrite <- Ew; symmetry; eapply guard_field_eval; eauto.
          exact (lookup_app_scope _ _ _ _ _ Hl Hy).
    Qed.

    (** A field that is in the type of an element is in the element. *)
    Lemma type_field_lookup_test s τ₁ ρ v d :
      type_field s τ₁ ρ ->
      data_type d τ₁ ->
      exists c, lookup_test s v d = Some c.
    Proof.
      intros [κ [τr [pf [? Hs]]]] Hd; subst.
      assert (Ht: nnrc_core_type nil (("y"%string, Rec κ τr pf)::nil)
                                 (NNRCUnop (OpDot s) (NNRCVar "y"%string)) ρ).
      { econstructor; [econstructor; exact Hs|constructor; reflexivity]. }
      destruct (typed_nnrc_core_yields_typed_data nil (("y"%string,d)::nil) _ _
                  (Forall2_nil _) (Forall2_cons ("y"%string,d) ("y"%string, Rec κ τr pf) (conj eq_refl Hd) (Forall2_nil _)) Ht) as [x [Ex _]].
      simpl in Ex.
      rewrite lookup_test_data_field.
      unfold data_field; rewrite Ex.
      eexists; reflexivity.
    Qed.

    (* ♯flatten({ e | y ∈ b }) ⇒ ♯flatten({ e' | y ∈ lookup_s(b, k) }) *)
    Lemma tnnrc_flatten_for_guard_lookup_arrow (y:var) (b e k e':nnrc) s :
      guard_walk y nil nil e = Some (s, k, e') ->
      tnnrc_rewrites_to
        (NNRCUnop OpFlatten (NNRCFor y b e))
        (NNRCUnop OpFlatten (NNRCFor y (NNRCBinop (OpBagLookup s) b k) e')).
    Proof.
      intros Hw τcenv τenv τout Ht.
      unfold nnrc_type in Ht; simpl in Ht.
      inversion Ht; clear Ht; subst.
      match goal with H: nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _ => inversion H; clear H; subst end.
      match goal with
      | Hb: nnrc_core_type _ _ (nnrc_to_nnrc_base b) (Coll ?t),
        He: nnrc_core_type _ _ (nnrc_to_nnrc_base e) _ |- _ =>
        rename Hb into Tb; rename He into Te; rename t into τe
      end.
      destruct (guard_walk_type τcenv y τe τenv e nil nil nil s k e' _
                  eq_refl (fun x => x) ltac:(intros ? ? ? HH; discriminate HH) Hw Te)
        as [Te' [ρ [Hfield Tk]]].
      split.
      - destruct Hfield as [κ [τr [pf [? Hs]]]]; subst.
        unfold nnrc_type; simpl.
        econstructor; [eassumption| ].
        econstructor; [ |exact Te'].
        econstructor; [eapply type_OpBagLookup; exact Hs|exact Tb|exact Tk].
      - intros cenv env Hcenv Henv.
        unfold nnrc_eval.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tb)
          as [db [Eb Db]].
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tk)
          as [kv [Ek _]].
        destruct (data_type_Col_inv Db) as [l ?]; subst db.
        rewrite !flatten_for_leaf_eval.
        simpl; rewrite Eb, Ek; simpl.
        set (f' := fun z => match nnrc_core_eval brand_relation_brands cenv ((y, z) :: env)
                                                 (nnrc_to_nnrc_base e') with
                            | Some (dcoll r) => Some r
                            | _ => None
                            end).
        transitivity (lift dcoll (olift (lift_flat_map f') (bag_lookup s l kv)));
          [ |destruct (bag_lookup s l kv); reflexivity].
        rewrite <- lift_flat_map_bag_lookup.
        f_equal.
        apply lift_flat_map_ext; intros z Hz.
        assert (Tz: data_type z τe) by (exact (dcoll_coll_in_inv Hz Db)).
        destruct (type_field_lookup_test s τe ρ kv z Hfield Tz) as [c Hc].
        destruct (guard_walk_eval τcenv cenv y z env e nil nil nil ((y,τe)::τenv)
                    s k e' _ kv Hcenv
                    (Forall2_cons (y,z) (y,τe) (conj eq_refl Tz) Henv)
                    Te eq_refl (fun x => x)
                    ltac:(intros ? ? HH; discriminate HH)
                    ltac:(intros ? HH; destruct HH) Hw Ek) as [Htrue Hfalse].
        simpl in Htrue, Hfalse.
        rewrite Hc; simpl.
        destruct c.
        + rewrite Htrue by exact Hc; reflexivity.
        + rewrite Hfalse by exact Hc; reflexivity.
    Qed.

    Lemma tfor_guard_lookup_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tfor_guard_lookup_fun e).
    Proof.
      destruct e as [ | | | |u e | | | | | ]; try reflexivity.
      destruct u; try reflexivity.
      destruct e as [ | | | | | |y b e | | | ]; try reflexivity.
      unfold tfor_guard_lookup_fun.
      destruct (guard_walk y nil nil e) as [[[s k] e']| ] eqn:Hw; try reflexivity.
      apply tnnrc_flatten_for_guard_lookup_arrow; exact Hw.
    Qed.
  End typing.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Let empty := NNRCConst (dcoll nil).
    Let content (x:var) : nnrc := NNRCEither (NNRCVar x) "l" (NNRCVar "l") "r" (NNRCVar "r").
    Let loop (body:nnrc) : nnrc :=
      NNRCUnop OpFlatten (NNRCFor "y" (NNRCGetConstant "lineitem") body).
    Let found (key body:nnrc) : nnrc :=
      NNRCUnop OpFlatten
        (NNRCFor "y"
           (NNRCBinop (OpBagLookup "lineitem.l_orderkey") (NNRCGetConstant "lineitem") key)
           body).
    Let column : nnrc := NNRCUnop (OpDot "lineitem.l_orderkey") (NNRCVar "y").
    Let result : nnrc := NNRCUnop OpBag (NNRCVar "y").

    (* the subquery of TPC-H q04: outer is a value or NULL, as the column *)
    Example tfor_guard_lookup_q04 :
      tfor_guard_lookup_fun
        (loop
           (NNRCLet "k" column
              (NNRCEither (NNRCVar "k")
                 "v" (NNRCIf (NNRCBinop OpEqual (content "k") (content "outer")) result empty)
                 "n" empty)))
      = found (NNRCUnop OpLeft (content "outer"))
           (NNRCLet "k" column (NNRCEither (NNRCVar "k") "v" result "n" empty)).
    Proof. reflexivity. Qed.

    (* the other orientation *)
    Example tfor_guard_lookup_q04_sym :
      tfor_guard_lookup_fun
        (loop
           (NNRCLet "k" column
              (NNRCEither (NNRCVar "k")
                 "v" (NNRCIf (NNRCBinop OpEqual (content "outer") (content "k")) result empty)
                 "n" empty)))
      = found (NNRCUnop OpLeft (content "outer"))
           (NNRCLet "k" column (NNRCEither (NNRCVar "k") "v" result "n" empty)).
    Proof. reflexivity. Qed.

    (* the column is not known to be a left value: it could be NULL, with the
       content of the outer value *)
    Example tfor_guard_lookup_no_either :
      let e := loop (NNRCLet "k" column
                       (NNRCIf (NNRCBinop OpEqual (content "k") (content "outer"))
                               result empty)) in
      tfor_guard_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* the other value is computed inside of the loop *)
    Example tfor_guard_lookup_inner_value :
      let e := loop
                 (NNRCLet "k" column
                    (NNRCLet "outer" (NNRCUnop (OpDot "lineitem.l_partkey") (NNRCVar "y"))
                       (NNRCEither (NNRCVar "k")
                          "v" (NNRCIf (NNRCBinop OpEqual (content "k") (content "outer"))
                                      result empty)
                          "n" empty))) in
      tfor_guard_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* below an unrelated condition and an unrelated either *)
    Example tfor_guard_lookup_tower :
      let c := NNRCUnop (OpDot "flag") (NNRCVar "y") in
      let o := NNRCUnop (OpDot "other") (NNRCVar "y") in
      let tower e := NNRCIf c (NNRCEither o "w" e "z" empty) empty in
      tfor_guard_lookup_fun
        (loop
           (tower
              (NNRCEither column
                 "v" (NNRCIf (NNRCBinop OpEqual
                                (NNRCEither column "l" (NNRCVar "l") "r" (NNRCVar "r"))
                                (content "outer")) result empty)
                 "n" empty)))
      = found (NNRCUnop OpLeft (content "outer"))
              (tower (NNRCEither column "v" result "n" empty)).
    Proof. reflexivity. Qed.

    (* a plain equality, below a let *)
    Example tfor_guard_lookup_plain :
      tfor_guard_lookup_fun
        (loop (NNRCLet "k" column
                 (NNRCIf (NNRCBinop OpEqual (NNRCVar "k") (NNRCVar "outer")) result empty)))
      = found (NNRCVar "outer") (NNRCLet "k" column result).
    Proof. reflexivity. Qed.
  End examples.

End NNRCGuardLookup.
