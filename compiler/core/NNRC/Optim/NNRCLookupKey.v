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

(* "for/lookup key": in the body of a loop over a lookup, the field looked up
   is the value looked up.

   BagLookup[f](s, v) is the bag of the records of s whose field f equals v.
   So in { b | x ∈ BagLookup[f](s, v) }, x.f is v. Replacing x.f by v removes
   the null tests that b makes again on x.f, and makes what follows depend on
   the outer value instead of the element. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Morphisms.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import NNRCRewriteUtil.
Require Import NNRCRewrite.
Require Import cNNRCVars.
Require Import TNNRCRewrite.
Require Import OptimizerStep.

Import ListNotations.

Section NNRCLookupKey.
  Local Open Scope nnrc_scope.
  Context {fruntime:foreign_runtime}.

  (** A value that costs nothing to copy. *)
  Definition lookup_key_cheap (v:nnrc) : bool :=
    match v with
    | NNRCVar _ | NNRCConst _ => true
    | NNRCUnop OpLeft (NNRCVar _) | NNRCUnop OpLeft (NNRCConst _) => true
    | _ => false
    end.

  (** The fields known in the elements of a chain of lookups, with their
      values: those that are cheap and do not mention [x]. *)
  Fixpoint lookup_key_fields (x:var) (s:nnrc) : list (string * nnrc) :=
    match s with
    | NNRCBinop (OpBagLookup f) s1 v =>
      if lookup_key_cheap v
         && (if in_dec string_dec x (nnrc_free_vars v) then false else true)
      then (f, v) :: lookup_key_fields x s1
      else lookup_key_fields x s1
    | _ => nil
    end.

  (** [either (left k) (xl → b1) (xr → b2)] is [let xl = k in b1], everywhere. *)
  Fixpoint either_left_known (e:nnrc) : nnrc :=
    match e with
    | NNRCGetConstant _ => e
    | NNRCVar _ => e
    | NNRCConst _ => e
    | NNRCBinop b e1 e2 =>
      NNRCBinop b (either_left_known e1) (either_left_known e2)
    | NNRCUnop u e1 => NNRCUnop u (either_left_known e1)
    | NNRCLet x e1 e2 =>
      NNRCLet x (either_left_known e1) (either_left_known e2)
    | NNRCFor x e1 e2 =>
      NNRCFor x (either_left_known e1) (either_left_known e2)
    | NNRCIf e1 e2 e3 =>
      NNRCIf (either_left_known e1) (either_left_known e2) (either_left_known e3)
    | NNRCEither ed xl el xr er =>
      match ed with
      | NNRCUnop OpLeft k =>
        NNRCLet xl (either_left_known k) (either_left_known el)
      | _ =>
        NNRCEither (either_left_known ed)
                   xl (either_left_known el) xr (either_left_known er)
      end
    | NNRCGroupBy g sl e1 => NNRCGroupBy g sl (either_left_known e1)
    end.

  (** Replace [x.f] by [v] in [b], stopping under the binders of [x] and of the
      free variables of [v]. *)
  Definition lookup_key_replace (x:var) (b:nnrc) (fv:string * nnrc) : nnrc :=
    nnrc_replace (NNRCUnop (OpDot (fst fv)) (NNRCVar x)) (snd fv)
                 (x :: nnrc_free_vars (snd fv)) b.

  Definition tfor_lookup_key_fun (e:nnrc) : nnrc :=
    match e with
    | NNRCFor x s b =>
      let b' := fold_left (lookup_key_replace x) (lookup_key_fields x s) b in
      if nnrc_eqdec b' b then e else NNRCFor x s (either_left_known b')
    | _ => e
    end.

  (** ** Examples, by computation *)

  Section Examples.
    Local Open Scope string_scope.

    Let x := NNRCVar "x".
    Let y := NNRCVar "y".
    Let z := NNRCVar "z".
    Let w := NNRCVar "w".
    Let t := NNRCGetConstant "T".
    Let empty := NNRCConst (dcoll nil).
    Let dot (a:string) (e:nnrc) := NNRCUnop (OpDot a) e.
    Let left (e:nnrc) := NNRCUnop OpLeft e.
    Let bag (e:nnrc) := NNRCUnop OpBag e.
    Let lookup (a:string) (s v:nnrc) := NNRCBinop (OpBagLookup a) s v.
    Let eq (e1 e2:nnrc) := NNRCBinop OpEqual e1 e2.

    (* The null test on the field looked up becomes a let. *)
    Example tfor_lookup_key_example_either :
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t (left y))
                 (NNRCEither (dot "a" x) "k" (bag (NNRCVar "k")) "r" empty))
      = NNRCFor "x" (lookup "a" t (left y))
                (NNRCLet "k" y (bag (NNRCVar "k"))).
    Proof. vm_compute. reflexivity. Qed.

    (* Both fields of a chain of lookups are known. *)
    Example tfor_lookup_key_example_chain :
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" (lookup "b" t (left z)) (left y))
                 (bag (eq (dot "a" x) (dot "b" x))))
      = NNRCFor "x" (lookup "a" (lookup "b" t (left z)) (left y))
                (bag (eq (left y) (left z))).
    Proof. vm_compute. reflexivity. Qed.

    (* The value looked up mentions the loop variable. *)
    Example tfor_lookup_key_example_mentions_x :
      let e := NNRCFor "x" (lookup "a" t (left x)) (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* The value looked up is not cheap: a field, a computation. *)
    Example tfor_lookup_key_example_not_cheap_dot :
      let e := NNRCFor "x" (lookup "a" t (dot "c" y)) (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    Example tfor_lookup_key_example_not_cheap_plus :
      let v := NNRCBinop (OpNatBinary NatPlus) y (NNRCConst (dnat 1%Z)) in
      let e := NNRCFor "x" (lookup "a" t v) (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* Under an inner loop on x, x.a is another field. *)
    Example tfor_lookup_key_example_rebound_x :
      let inner := NNRCFor "x" t (bag (dot "a" x)) in
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t y)
                 (NNRCBinop OpBagUnion (bag (dot "a" x)) inner))
      = NNRCFor "x" (lookup "a" t y)
                (NNRCBinop OpBagUnion (bag y) inner).
    Proof. vm_compute. reflexivity. Qed.

    (* Under a binder of y, y is another variable. *)
    Example tfor_lookup_key_example_rebound_y :
      let inner := NNRCFor "y" t (bag (eq (dot "a" x) y)) in
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t y)
                 (NNRCBinop OpBagUnion (bag (dot "a" x)) inner))
      = NNRCFor "x" (lookup "a" t y)
                (NNRCBinop OpBagUnion (bag y) inner).
    Proof. vm_compute. reflexivity. Qed.

    (* A record field that only copies the key is left alone. *)
    Example tfor_lookup_key_example_rec_copy :
      let e := NNRCFor "x" (lookup "a" t (left y))
                       (bag (NNRCUnop (OpRec "a") (dot "a" x))) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* An operand of a comparison is replaced. *)
    Example tfor_lookup_key_example_equal :
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t (left y)) (bag (eq (dot "a" x) w)))
      = NNRCFor "x" (lookup "a" t (left y)) (bag (eq (left y) w)).
    Proof. vm_compute. reflexivity. Qed.

    (* The collection is not a lookup. *)
    Example tfor_lookup_key_example_no_lookup :
      let e := NNRCFor "x" t (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* A second application changes nothing. *)
    Example tfor_lookup_key_example_twice :
      let e := NNRCFor "x" (lookup "a" t (left y))
                       (NNRCEither (dot "a" x) "k" (bag (NNRCVar "k")) "r" empty) in
      tfor_lookup_key_fun (tfor_lookup_key_fun e) = tfor_lookup_key_fun e.
    Proof. vm_compute. reflexivity. Qed.

  End Examples.

End NNRCLookupKey.

(** ** Correctness *)

Section TNNRCLookupKey.
  Local Open Scope nnrc_scope.
  Context {m:basic_model}.

  Transparent nnrc_type.
  Transparent nnrc_eval.
  Transparent nnrc_to_nnrc_base.

  (** ** either on a left value *)

  Lemma teither_of_left (k:nnrc) xl el xr er :
    tnnrc_rewrites_to (NNRCEither (NNRCUnop OpLeft k) xl el xr er)
                      (NNRCLet xl k el).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - intros h cenv env _ _.
      unfold nnrc_eval; simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base k)); reflexivity.
    - intros τcenv τenv τout Ht.
      unfold nnrc_type in Ht |- *; simpl in Ht |- *.
      inversion Ht; clear Ht; subst.
      match goal with
      | H: nnrc_core_type _ _ (NNRCUnop OpLeft _) _ |- _ =>
        inversion H; clear H; subst
      end.
      match goal with
      | H: unary_op_type OpLeft _ _ |- _ => inversion H; clear H; subst
      end.
      match goal with
      | H: proj1_sig ?a = proj1_sig τl |- _ =>
        assert (E: a = τl) by (apply rtype_fequal; exact H); subst a
      end.
      econstructor; eassumption.
  Qed.

  Lemma either_left_known_correctness (e:nnrc) :
    tnnrc_rewrites_to e (either_left_known e).
  Proof.
    assert (H: tnnrc_rewrites_to e (either_left_known e)
               /\ (forall u k, e = NNRCUnop u k ->
                               tnnrc_rewrites_to k (either_left_known k))).
    { induction e; (split; [ |intros u0 k0 E; try discriminate E]); simpl;
        try reflexivity.
      - apply tproper_NNRCBinop; [reflexivity|apply IHe1|apply IHe2].
      - apply tproper_NNRCUnop; [reflexivity|apply IHe].
      - inversion E; subst; apply IHe.
      - apply tproper_NNRCLet; [reflexivity|apply IHe1|apply IHe2].
      - apply tproper_NNRCFor; [reflexivity|apply IHe1|apply IHe2].
      - apply tproper_NNRCIf; [apply IHe1|apply IHe2|apply IHe3].
      - assert (Hother:
                  tnnrc_rewrites_to
                    (NNRCEither e1 v e2 v0 e3)
                    (NNRCEither (either_left_known e1)
                                v (either_left_known e2)
                                v0 (either_left_known e3)))
          by (apply tproper_NNRCEither;
              [apply IHe1|reflexivity|apply IHe2|reflexivity|apply IHe3]).
        destruct e1; try exact Hother.
        destruct u; try exact Hother.
        etransitivity; [apply teither_of_left| ].
        apply tproper_NNRCLet; [reflexivity| |apply IHe2].
        apply (proj2 IHe1 OpLeft); reflexivity.
      - apply tproper_NNRCGroupBy; [reflexivity|reflexivity|apply IHe]. }
    apply H.
  Qed.

  (** ** The fields known in the elements of a chain of lookups *)

  Lemma bag_lookup_elements f v l l' d :
    bag_lookup f l v = Some l' -> In d l' ->
    In d l /\ exists r, d = drec r /\ edot r f = Some v.
  Proof.
    unfold bag_lookup.
    revert l'; induction l as [|a l IHl]; simpl; intros l' Hl Hin.
    - inversion Hl; subst; destruct Hin.
    - destruct a as [ | | | | | |r| | | | ]; try discriminate.
      destruct (edot r f) as [w| ] eqn:Hdot; simpl in Hl; try discriminate.
      match type of Hl with
      | context [lift_filter ?g l] => destruct (lift_filter g l) as [l''| ] eqn:Hrec
      end; try discriminate.
      assert (Htail: In d l'' ->
                     (drec r = d \/ In d l)
                     /\ exists r0, d = drec r0 /\ edot r0 f = Some v).
      { intros Hd; destruct (IHl _ eq_refl Hd); auto. }
      destruct (data_eq_dec w v) as [?|?]; inversion Hl; subst; auto.
      destruct Hin as [?|Hin]; auto.
      subst d; split; eauto.
  Qed.

  Lemma lookup_key_fields_eval h cenv env x s f v l :
    In (f, v) (lookup_key_fields x s) ->
    @nnrc_eval _ h cenv env s = Some (dcoll l) ->
    ~ In x (nnrc_free_vars v)
    /\ forall d, In d l ->
         exists r dv, d = drec r /\ edot r f = Some dv
                      /\ @nnrc_eval _ h cenv env v = Some dv.
  Proof.
    revert l; induction s; simpl; intros lx Hin Hs; try contradiction.
    destruct b; try contradiction.
    unfold nnrc_eval in Hs; simpl in Hs.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base s1))
      as [d1| ] eqn:Hs1; simpl in Hs; try discriminate.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base s2))
      as [d2| ] eqn:Hs2; simpl in Hs; try discriminate.
    destruct d1 as [ | | | | |l1| | | | | ]; try discriminate.
    destruct (bag_lookup s l1 d2) as [l2| ] eqn:Hl; simpl in Hs; try discriminate.
    inversion Hs; subst l2; clear Hs.
    assert (Htail: In (f, v) (lookup_key_fields x s1) ->
                   ~ In x (nnrc_free_vars v)
                   /\ forall d, In d lx ->
                        exists r dv, d = drec r /\ edot r f = Some dv
                                     /\ @nnrc_eval _ h cenv env v = Some dv).
    { intros Hin1.
      destruct (IHs1 l1 Hin1) as [nin Helts].
      { unfold nnrc_eval; exact Hs1. }
      split; trivial; intros d Hd.
      apply Helts; apply (bag_lookup_elements _ _ _ _ _ Hl Hd). }
    destruct (lookup_key_cheap s2
              && (if in_dec string_dec x (nnrc_free_vars s2) then false else true))
      eqn:Hguard; auto.
    destruct Hin as [E|Hin]; auto.
    inversion E; subst; clear E.
    apply Bool.andb_true_iff in Hguard; destruct Hguard as [_ Hnin].
    destruct (in_dec string_dec x (nnrc_free_vars v)) as [?|nin]; try discriminate.
    split; trivial; intros d Hd.
    destruct (bag_lookup_elements _ _ _ _ _ Hl Hd) as [_ [r [? Hr]]].
    exists r, d2; auto.
  Qed.

  Lemma lookup_key_fields_nin x s f v :
    In (f, v) (lookup_key_fields x s) -> ~ In x (nnrc_free_vars v).
  Proof.
    induction s; simpl; intros Hin; try contradiction.
    destruct b; try contradiction.
    destruct (lookup_key_cheap s2
              && (if in_dec string_dec x (nnrc_free_vars s2) then false else true))
      eqn:Hguard; auto.
    destruct Hin as [E|Hin]; auto.
    inversion E; subst; clear E.
    apply Bool.andb_true_iff in Hguard; destruct Hguard as [_ Hnin].
    destruct (in_dec string_dec x (nnrc_free_vars v)); trivial; discriminate.
  Qed.

  (** The premises of the typing rule of a lookup. *)
  Lemma lookup_key_op_type_inv f σ τ₂ τ₁ :
    binary_op_type (OpBagLookup f) σ τ₂ (Coll τ₁) ->
    σ = Coll τ₁ /\ exists κ τr pf, τ₁ = Rec κ τr pf /\ tdot τr f = Some τ₂.
  Proof.
    intros H; inversion H; subst.
    assert (E: τ₁ = Rec k τr pf) by (apply rtype_fequal; simpl; congruence).
    subst τ₁; split; [apply rtype_fequal; reflexivity|eauto].
  Qed.

  Lemma lookup_key_fields_type τcenv τenv x s f v τ₁ :
    In (f, v) (lookup_key_fields x s) ->
    nnrc_type τcenv τenv s (Coll τ₁) ->
    exists κ τr pf τ,
      τ₁ = Rec κ τr pf /\ tdot τr f = Some τ /\ nnrc_type τcenv τenv v τ.
  Proof.
    unfold nnrc_type.
    revert τ₁; induction s; simpl; intros τ₁ Hin Ht; try contradiction.
    destruct b; try contradiction.
    inversion Ht; clear Ht; subst.
    match goal with
    | H: binary_op_type (OpBagLookup _) _ _ _ |- _ =>
      destruct (lookup_key_op_type_inv _ _ _ _ H) as [E [κ [τr [pf [E1 Hdot]]]]]
    end.
    subst.
    assert (Htail: In (f, v) (lookup_key_fields x s1) ->
                   exists κ0 τr0 pf0 τ,
                     Rec κ τr pf = Rec κ0 τr0 pf0 /\ tdot τr0 f = Some τ
                     /\ nnrc_core_type τcenv τenv (nnrc_to_nnrc_base v) τ)
      by (intros Hin1; apply IHs1; assumption).
    destruct (lookup_key_cheap s2
              && (if in_dec string_dec x (nnrc_free_vars s2) then false else true));
      auto.
    destruct Hin as [E|Hin]; auto.
    inversion E; subst; clear E.
    do 4 eexists; eauto.
  Qed.

  (** ** Replacing the field looked up by the value looked up *)

  Lemma lookup_key_replace_eval h cenv env x s b f v :
    In (f, v) (lookup_key_fields x s) ->
    @nnrc_eval _ h cenv env (NNRCFor x s (lookup_key_replace x b (f, v)))
    = @nnrc_eval _ h cenv env (NNRCFor x s b).
  Proof.
    intros Hin.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base s))
      as [d| ] eqn:Hs; trivial.
    destruct d as [ | | | | |l| | | | | ]; trivial.
    destruct (lookup_key_fields_eval h cenv env x s f v l Hin) as [nin Helts].
    { unfold nnrc_eval; exact Hs. }
    f_equal; apply lift_map_ext; intros d Hd.
    destruct (Helts d Hd) as [r [dv [? [Hr Hv]]]]; subst d.
    unfold lookup_key_replace; simpl fst; simpl snd.
    apply (@nnrc_replace_eval _ (NNRCUnop (OpDot f) (NNRCVar x)) v
                              (x :: nnrc_free_vars v) b).
    - intros z [?|[]]; subst; simpl; auto.
    - intros z Hz; simpl; auto.
    - pose proof (@nnrc_eval_remove_free_env _ h cenv nil x (drec r) env v nin) as R.
      simpl app in R; rewrite R, Hv.
      unfold nnrc_eval; simpl.
      unfold var in *; destruct (equiv_dec x x) as [_|n]; [exact Hr|elim n; reflexivity].
  Qed.

  Lemma tfor_lookup_key_arrow (x:var) (s b:nnrc) (f:string) (v:nnrc) :
    In (f, v) (lookup_key_fields x s) ->
    tnnrc_rewrites_to (NNRCFor x s b) (NNRCFor x s (lookup_key_replace x b (f, v))).
  Proof.
    intros Hin.
    apply nnrc_rewrites_typed_with_untyped.
    - intros h cenv env _ _.
      symmetry; apply lookup_key_replace_eval; trivial.
    - intros τcenv τenv τout Ht.
      unfold nnrc_type in Ht |- *; simpl in Ht |- *.
      inversion Ht; clear Ht; subst.
      econstructor; [eassumption| ].
      unfold lookup_key_replace; simpl fst; simpl snd.
      apply (@nnrc_replace_type _ (NNRCUnop (OpDot f) (NNRCVar x)) v
                                (x :: nnrc_free_vars v) b).
      + intros z [?|[]]; subst; simpl; auto.
      + intros z Hz; simpl; auto.
      + intros τ' Hty.
        match goal with
        | Hs: nnrc_core_type _ _ (nnrc_to_nnrc_base s) (Coll ?t) |- _ =>
          destruct (lookup_key_fields_type τcenv τenv x s f v t Hin Hs)
            as [κ [τr [pf [τ [E [Hdot Hv]]]]]]; subst t
        end.
        assert (E: τ' = τ).
        { apply (nnrc_dot_path_type_unique (NNRCUnop (OpDot f) (NNRCVar x)) x
                   τcenv ((x, Rec κ τr pf) :: τenv)); trivial.
          unfold nnrc_type; simpl.
          eapply type_cNNRCUnop; [eapply type_OpDot; exact Hdot| ].
          apply type_cNNRCVar; simpl.
          unfold var in *; destruct (equiv_dec x x) as [_|n]; [reflexivity|elim n; reflexivity]. }
        subst τ'.
        apply (@nnrc_type_remove_free_env _ τcenv nil x (Rec κ τr pf) τenv v τ
                                          (lookup_key_fields_nin x s f v Hin)).
        exact Hv.
      + assumption.
  Qed.

  Lemma tfor_lookup_key_fields_arrow (x:var) (s b:nnrc) (l:list (string * nnrc)) :
    incl l (lookup_key_fields x s) ->
    tnnrc_rewrites_to (NNRCFor x s b)
                      (NNRCFor x s (fold_left (lookup_key_replace x) l b)).
  Proof.
    revert b; induction l as [|[f v] l IHl]; simpl; intros b Hincl.
    - reflexivity.
    - etransitivity.
      + apply (tfor_lookup_key_arrow x s b f v); apply Hincl; simpl; auto.
      + apply IHl; intros z Hz; apply Hincl; simpl; auto.
  Qed.

  Lemma tfor_lookup_key_fun_correctness (e:nnrc) :
    tnnrc_rewrites_to e (tfor_lookup_key_fun e).
  Proof.
    destruct e; try reflexivity; unfold tfor_lookup_key_fun.
    match goal with
    | |- context [if ?c then _ else _] => destruct c
    end; try reflexivity.
    etransitivity.
    - apply tfor_lookup_key_fields_arrow; apply incl_refl.
    - apply tproper_NNRCFor;
        [reflexivity|reflexivity|apply either_left_known_correctness].
  Qed.

End TNNRCLookupKey.

(** ** The optimizer step *)

Definition tfor_lookup_key_step {fruntime:foreign_runtime}
  := mkOptimizerStep
       "for/lookup key" (* name *)
       "In a loop over a lookup, replace the field looked up by the value looked up" (* description *)
       "tfor_lookup_key_fun" (* lemma name *)
       tfor_lookup_key_fun (* lemma *).

Definition tfor_lookup_key_step_correct {model:basic_model}
  := mkOptimizerStepModel tfor_lookup_key_step tfor_lookup_key_fun_correctness.

(** * "let/lookup key": the lookup is bound by a let *)

(** In [let t = L in body], where [L] is a chain of lookups, every element of
    [t] already has the fields of [L]: [t] is equal to the chain of the same
    lookups applied to [t] itself. Writing that chain in place of [t] makes the
    loops over [t] loops over a lookup; [f] rewrites them, and the chain is
    then replaced by [t] again. *)

Section NNRCLetLookupKey.
  Local Open Scope nnrc_scope.
  Context {fruntime:foreign_runtime}.

  (** The lookups of [keys] around [e]. *)
  Definition lookup_key_wrap (keys:list (string * nnrc)) (e:nnrc) : nnrc :=
    fold_right (fun fv acc => NNRCBinop (OpBagLookup (fst fv)) acc (snd fv)) e keys.

  (** [f] is the rewrite applied to the body while [t] is written as a chain. *)
  Definition tlet_lookup_key_with (f:nnrc -> nnrc) (e:nnrc) : nnrc :=
    match e with
    | NNRCLet t l body =>
      match lookup_key_fields t l with
      | nil => e
      | keys =>
        let w := lookup_key_wrap keys (NNRCVar t) in
        let avoid := t :: concat (map (fun fv => nnrc_free_vars (snd fv)) keys) in
        let body1 := nnrc_replace (NNRCVar t) w avoid body in
        let body2 := f body1 in
        let body3 := nnrc_replace w (NNRCVar t) avoid body2 in
        NNRCLet t l body3
      end
    | _ => e
    end.

End NNRCLetLookupKey.

Section TNNRCLetLookupKey.
  Local Open Scope nnrc_scope.
  Context {m:basic_model}.

  Transparent nnrc_type.
  Transparent nnrc_eval.
  Transparent nnrc_to_nnrc_base.

  (** Looking up a field that all the records already have keeps them all. *)
  Lemma bag_lookup_all f v l :
    (forall d, In d l -> exists r, d = drec r /\ edot r f = Some v) ->
    bag_lookup f l v = Some l.
  Proof.
    unfold bag_lookup.
    induction l as [|a l IHl]; simpl; intros Hall; trivial.
    destruct (Hall a (or_introl eq_refl)) as [r [E Hr]]; subst a.
    rewrite Hr; simpl.
    rewrite IHl by auto.
    destruct (data_eq_dec v v) as [_|n]; [reflexivity|elim n; reflexivity].
  Qed.

  (** A key has a value even when the collection is empty. *)
  Lemma lookup_key_fields_value h cenv env x s f v d :
    In (f, v) (lookup_key_fields x s) ->
    @nnrc_eval _ h cenv env s = Some d ->
    exists l dv, d = dcoll l /\ @nnrc_eval _ h cenv env v = Some dv
                 /\ forall z, In z l -> exists r, z = drec r /\ edot r f = Some dv.
  Proof.
    revert d; induction s; simpl; intros dx Hin Hs; try contradiction.
    destruct b; try contradiction.
    unfold nnrc_eval in Hs; simpl in Hs.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base s1))
      as [d1| ] eqn:Hs1; simpl in Hs; try discriminate.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base s2))
      as [d2| ] eqn:Hs2; simpl in Hs; try discriminate.
    destruct d1 as [ | | | | |l1| | | | | ]; try discriminate.
    destruct (bag_lookup s l1 d2) as [l2| ] eqn:Hl; simpl in Hs; try discriminate.
    inversion Hs; subst dx; clear Hs.
    assert (Htail: In (f, v) (lookup_key_fields x s1) ->
                   exists l dv, dcoll l2 = dcoll l
                                /\ @nnrc_eval _ h cenv env v = Some dv
                                /\ forall z, In z l ->
                                     exists r, z = drec r /\ edot r f = Some dv).
    { intros Hin1.
      destruct (IHs1 (dcoll l1) Hin1) as [lx [dv [E [Hv Helts]]]].
      { unfold nnrc_eval; exact Hs1. }
      inversion E; subst lx.
      exists l2, dv; split; [reflexivity|split; trivial].
      intros z Hz; apply Helts; apply (bag_lookup_elements _ _ _ _ _ Hl Hz). }
    destruct (lookup_key_cheap s2
              && (if in_dec string_dec x (nnrc_free_vars s2) then false else true));
      auto.
    destruct Hin as [E|Hin]; auto.
    inversion E; subst; clear E.
    exists l2, d2; split; [reflexivity|split].
    - unfold nnrc_eval; exact Hs2.
    - intros z Hz; apply (bag_lookup_elements _ _ _ _ _ Hl Hz).
  Qed.

  (** Where [t] is bound to the value of [l], the chain around [t] is [t]. *)
  Lemma lookup_key_wrap_eval h cenv env t l d keys :
    incl keys (lookup_key_fields t l) ->
    @nnrc_eval _ h cenv env l = Some d ->
    @nnrc_eval _ h cenv ((t,d)::env) (lookup_key_wrap keys (NNRCVar t)) = Some d.
  Proof.
    intros Hincl Hl.
    induction keys as [|[f v] keys IHkeys]; simpl.
    - unfold nnrc_eval; simpl.
      unfold var in *; destruct (equiv_dec t t) as [_|n];
        [reflexivity|elim n; reflexivity].
    - assert (Hin: In (f, v) (lookup_key_fields t l))
        by (apply Hincl; simpl; auto).
      destruct (lookup_key_fields_value h cenv env t l f v d Hin Hl)
        as [lx [dv [E [Hv Helts]]]]; subst d.
      assert (Hv': @nnrc_eval _ h cenv ((t,dcoll lx)::env) v = Some dv).
      { pose proof (@nnrc_eval_remove_free_env _ h cenv nil t (dcoll lx) env v
                      (lookup_key_fields_nin t l f v Hin)) as R.
        simpl app in R; rewrite R; exact Hv. }
      assert (IH: @nnrc_eval _ h cenv ((t,dcoll lx)::env)
                             (lookup_key_wrap keys (NNRCVar t)) = Some (dcoll lx))
        by (apply IHkeys; intros z Hz; apply Hincl; simpl; auto).
      unfold nnrc_eval in IH, Hv' |- *; simpl.
      rewrite IH, Hv'; simpl.
      rewrite (bag_lookup_all f dv lx Helts); reflexivity.
  Qed.

  (** The type of a chain of lookups is a collection type. *)
  Lemma lookup_key_fields_coll_type τcenv τenv x s f v σ :
    In (f, v) (lookup_key_fields x s) ->
    nnrc_type τcenv τenv s σ ->
    exists τ, σ = Coll τ.
  Proof.
    unfold nnrc_type.
    destruct s; simpl; intros Hin Ht; try contradiction.
    destruct b; try contradiction.
    inversion Ht; subst.
    match goal with
    | H: binary_op_type (OpBagLookup _) _ _ _ |- _ => inversion H; subst
    end.
    eauto.
  Qed.

  (** The chain around [t] has the type of the value bound to [t]. *)
  Lemma lookup_key_wrap_type τcenv τenv t l σ keys :
    incl keys (lookup_key_fields t l) ->
    nnrc_type τcenv τenv l σ ->
    nnrc_type τcenv ((t,σ)::τenv) (lookup_key_wrap keys (NNRCVar t)) σ.
  Proof.
    intros Hincl Hl.
    induction keys as [|[f v] keys IHkeys]; simpl.
    - unfold nnrc_type; simpl.
      apply type_cNNRCVar; simpl.
      unfold var in *; destruct (equiv_dec t t) as [_|n];
        [reflexivity|elim n; reflexivity].
    - assert (Hin: In (f, v) (lookup_key_fields t l))
        by (apply Hincl; simpl; auto).
      destruct (lookup_key_fields_coll_type τcenv τenv t l f v σ Hin Hl)
        as [τ₁ E]; subst σ.
      destruct (lookup_key_fields_type τcenv τenv t l f v τ₁ Hin Hl)
        as [κ [τr [pf [τ [E [Hdot Hv]]]]]]; subst τ₁.
      unfold nnrc_type; simpl.
      eapply type_cNNRCBinop.
      + eapply type_OpBagLookup; exact Hdot.
      + apply IHkeys; intros z Hz; apply Hincl; simpl; auto.
      + apply (@nnrc_type_remove_free_env _ τcenv nil t (Coll (Rec κ τr pf))
                                          τenv v τ
                                          (lookup_key_fields_nin t l f v Hin)).
        exact Hv.
  Qed.

  (** A chain of lookups has the type of its innermost collection. *)
  Lemma lookup_key_wrap_type_inv τcenv τenv keys e σ :
    nnrc_type τcenv τenv (lookup_key_wrap keys e) σ ->
    nnrc_type τcenv τenv e σ.
  Proof.
    unfold nnrc_type.
    revert σ; induction keys as [|[f v] keys IHkeys]; simpl; intros σ Ht; trivial.
    inversion Ht; subst.
    match goal with
    | H: binary_op_type (OpBagLookup _) _ _ _ |- _ => inversion H; subst
    end.
    apply IHkeys; assumption.
  Qed.

  Lemma lookup_key_wrap_free_vars keys e :
    incl (nnrc_free_vars (lookup_key_wrap keys e))
         (nnrc_free_vars e
                         ++ concat (map (fun fv => nnrc_free_vars (snd fv)) keys)).
  Proof.
    induction keys as [|fv keys IHkeys]; simpl; intros z Hz.
    - rewrite app_nil_r; exact Hz.
    - rewrite !in_app_iff.
      apply in_app_iff in Hz; destruct Hz as [Hz|Hz]; auto.
      apply IHkeys in Hz; apply in_app_iff in Hz; tauto.
  Qed.

  (** Changing the body of a let, knowing what the variable is bound to. *)
  Lemma tlet_body_arrow (t:var) (l b1 b2:nnrc) :
    (forall h cenv env d,
        @nnrc_eval _ h cenv env l = Some d ->
        @nnrc_eval _ h cenv ((t,d)::env) b1 = @nnrc_eval _ h cenv ((t,d)::env) b2) ->
    (forall τcenv τenv σ τ,
        nnrc_type τcenv τenv l σ ->
        nnrc_type τcenv ((t,σ)::τenv) b1 τ ->
        nnrc_type τcenv ((t,σ)::τenv) b2 τ) ->
    tnnrc_rewrites_to (NNRCLet t l b1) (NNRCLet t l b2).
  Proof.
    intros Heval Htype.
    apply nnrc_rewrites_typed_with_untyped.
    - intros h cenv env _ _.
      unfold nnrc_eval in *; simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base l))
        as [d| ] eqn:Hl; trivial.
      apply Heval; exact Hl.
    - intros τcenv τenv τout Ht.
      unfold nnrc_type in Ht |- *; simpl in Ht |- *.
      inversion Ht; subst.
      econstructor; [eassumption| ].
      eapply Htype; eassumption.
  Qed.

  Lemma tlet_lookup_key_with_correctness (f:nnrc -> nnrc) :
    (forall e, tnnrc_rewrites_to e (f e)) ->
    forall e, tnnrc_rewrites_to e (tlet_lookup_key_with f e).
  Proof.
    intros Hf e.
    destruct e as [ | | | | |t l body| | | | ]; try reflexivity.
    unfold tlet_lookup_key_with.
    destruct (lookup_key_fields t l) as [|k0 ks] eqn:Hkeys; [reflexivity| ].
    rewrite <- Hkeys.
    set (keys := lookup_key_fields t l).
    set (w := lookup_key_wrap keys (NNRCVar t)).
    set (avoid := t :: concat (map (fun fv => nnrc_free_vars (snd fv)) keys)).
    cbv zeta.
    assert (Hincl: incl keys (lookup_key_fields t l)) by apply incl_refl.
    assert (Hp: incl (nnrc_free_vars (NNRCVar t)) avoid)
      by (intros z [?|[]]; subst; simpl; auto).
    assert (Hw: incl (nnrc_free_vars w) avoid)
      by (intros z Hz; apply lookup_key_wrap_free_vars in Hz; exact Hz).
    assert (Heq: forall h cenv env d,
               @nnrc_eval _ h cenv env l = Some d ->
               @nnrc_eval _ h cenv ((t,d)::env) (NNRCVar t)
               = @nnrc_eval _ h cenv ((t,d)::env) w).
    { intros h cenv env d Hl; unfold w.
      rewrite (lookup_key_wrap_eval h cenv env t l d keys Hincl Hl).
      unfold nnrc_eval; simpl.
      unfold var in *; destruct (equiv_dec t t) as [_|n];
        [reflexivity|elim n; reflexivity]. }
    set (body1 := nnrc_replace (NNRCVar t) w avoid body).
    etransitivity; [apply (tlet_body_arrow t l body body1)| ].
    - intros h cenv env d Hl; unfold body1; symmetry.
      apply nnrc_replace_eval; auto.
    - intros τcenv τenv σ τ Hl Hb; unfold body1.
      apply nnrc_replace_type; trivial.
      intros τ' Ht.
      assert (E: τ' = σ).
      { unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H: lookup _ _ t = Some _ |- _ => simpl in H; rename H into Hlk
        end.
        unfold var in *; destruct (equiv_dec t t) as [_|n];
          [congruence|elim n; reflexivity]. }
      subst τ'; apply (lookup_key_wrap_type _ _ t l); trivial.
    - etransitivity;
        [apply tproper_NNRCLet; [reflexivity|reflexivity|apply (Hf body1)]| ].
      apply tlet_body_arrow.
      + intros h cenv env d Hl; symmetry.
        apply nnrc_replace_eval; auto.
        symmetry; auto.
      + intros τcenv τenv σ τ Hl Hb.
        apply nnrc_replace_type; trivial.
        intros τ' Ht.
        apply (lookup_key_wrap_type_inv _ _ keys); exact Ht.
  Qed.

End TNNRCLetLookupKey.
