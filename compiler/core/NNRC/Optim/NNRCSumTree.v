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

(* Sum of a tree of [let], [if] and [either] whose leaves are singleton or
   empty bags:

   natSum (either x.a | left p -> {p} | right _ -> {})
   is either x.a | left p -> p | right _ -> 0.

   The rewrite is typed: [natSum {e}] fails when [e] is not an integer. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import OptimizerStep.

Import ListNotations.

Section NNRCSumTree.
  Local Open Scope nnrc_scope.
  Local Open Scope string.

  Context {fruntime:foreign_runtime}.

  (** The tree of the elements of [e], when [e] is a tree of [let], [if] and
      [either] whose leaves are singleton or empty bags. *)
  Fixpoint nnrc_sum_tree (e:nnrc) : option nnrc :=
    match e with
    | NNRCUnop OpBag e1 => Some e1
    | NNRCConst (dcoll nil) => Some (NNRCConst (dnat 0))
    | NNRCLet x e1 e2 => lift (NNRCLet x e1) (nnrc_sum_tree e2)
    | NNRCIf e1 e2 e3 =>
      match nnrc_sum_tree e2, nnrc_sum_tree e3 with
      | Some e2', Some e3' => Some (NNRCIf e1 e2' e3')
      | _, _ => None
      end
    | NNRCEither ed xl el xr er =>
      match nnrc_sum_tree el, nnrc_sum_tree er with
      | Some el', Some er' => Some (NNRCEither ed xl el' xr er')
      | _, _ => None
      end
    | _ => None
    end.

  Definition tnatsum_tree_fun (e:nnrc) : nnrc :=
    match e with
    | NNRCUnop OpNatSum e1 =>
      match nnrc_sum_tree e1 with
      | Some e1' => e1'
      | None => e
      end
    | _ => e
    end.

  Definition tnatsum_tree_step
    := mkOptimizerStep
         "natsum/tree" (* name *)
         "Sum of a tree of let, if and either whose leaves are singleton or empty bags: the tree of the elements" (* description *)
         "tnatsum_tree_fun" (* lemma name *)
         tnatsum_tree_fun (* lemma *).

  Section examples.
    Let x := NNRCVar "x".
    Let p := NNRCVar "p".
    Let bag (e:nnrc) := NNRCUnop OpBag e.
    Let empty : nnrc := NNRCConst (dcoll nil).
    Let zero : nnrc := NNRCConst (dnat 0).
    Let natsum (e:nnrc) := NNRCUnop OpNatSum e.

    (* natSum (either x.a | left p -> {p} | right _ -> {}) *)
    Let q_either :=
      natsum (NNRCEither (NNRCUnop (OpDot "a") x) "p" (bag p) "q" empty).

    Example natsum_tree_either :
      tnatsum_tree_fun q_either
      = NNRCEither (NNRCUnop (OpDot "a") x) "p" p "q" zero.
    Proof. reflexivity. Qed.

    (* a let above an either and an if: all the leaves are folded *)
    Example natsum_tree_let_either_if :
      tnatsum_tree_fun
        (natsum (NNRCLet "y" (NNRCUnop (OpDot "a") x)
                         (NNRCEither (NNRCVar "y")
                                     "p" (NNRCIf (NNRCUnop (OpDot "b") x)
                                                 (bag p) empty)
                                     "q" (bag (NNRCUnop (OpDot "c") x)))))
      = NNRCLet "y" (NNRCUnop (OpDot "a") x)
                (NNRCEither (NNRCVar "y")
                            "p" (NNRCIf (NNRCUnop (OpDot "b") x) p zero)
                            "q" (NNRCUnop (OpDot "c") x)).
    Proof. reflexivity. Qed.

    (* left unchanged: a leaf that is a variable *)
    Example natsum_tree_var_leaf :
      let e := natsum (NNRCIf x (bag p) (NNRCVar "l")) in
      tnatsum_tree_fun e = e.
    Proof. reflexivity. Qed.

    (* left unchanged: a leaf that is a flatten *)
    Example natsum_tree_flatten_leaf :
      let e := natsum (NNRCIf x (bag p) (NNRCUnop OpFlatten (NNRCVar "l"))) in
      tnatsum_tree_fun e = e.
    Proof. reflexivity. Qed.

    (* left unchanged: a constant bag that is not empty *)
    Example natsum_tree_const_leaf :
      let e := natsum (NNRCIf x (bag p) (NNRCConst (dcoll (dnat 1 :: nil)))) in
      tnatsum_tree_fun e = e.
    Proof. reflexivity. Qed.

    (* left unchanged: another operator above the tree *)
    Example natsum_tree_other_operator :
      let e := NNRCUnop OpCount (NNRCIf x (bag p) empty) in
      tnatsum_tree_fun e = e.
    Proof. reflexivity. Qed.

    (* both sides give the same value *)
    Example natsum_tree_either_eval (h:brand_relation_t) :
      let env := ("x", drec (("a", dleft (dnat 3)) :: nil)) :: nil in
      @nnrc_eval _ h nil env q_either = Some (dnat 3)
      /\ @nnrc_eval _ h nil env (tnatsum_tree_fun q_either) = Some (dnat 3).
    Proof. split; reflexivity. Qed.

  End examples.

End NNRCSumTree.

Section TNNRCSumTree.
  Local Open Scope nnrc_scope.

  Context {m:basic_model}.

  (** On a well typed tree, the tree of the elements has type [Nat] and
      evaluates like the sum of the tree. *)
  Lemma nnrc_sum_tree_correct τcenv (e:nnrc) :
    forall e' τenv,
      nnrc_sum_tree e = Some e' ->
      nnrc_type τcenv τenv e (Coll Nat) ->
      nnrc_type τcenv τenv e' Nat
      /\ (forall cenv env,
             bindings_type cenv τcenv ->
             bindings_type env τenv ->
             @nnrc_eval _ brand_relation_brands cenv env (NNRCUnop OpNatSum e)
             = @nnrc_eval _ brand_relation_brands cenv env e').
  Proof.
    unfold nnrc_type.
    induction e; intros e' τenv Hs Ht; simpl in Hs; try discriminate.
    - (* const *)
      destruct d; try discriminate.
      destruct l; try discriminate.
      inversion Hs; subst; clear Hs.
      split.
      + simpl; repeat constructor.
      + intros; reflexivity.
    - (* unop *)
      destruct u; try discriminate.
      inversion Hs; subst; clear Hs.
      simpl in Ht; inversion Ht; subst; clear Ht.
      match goal with
      | H : unary_op_type OpBag _ _ |- _ => inversion H; subst
      end.
      match goal with
      | H : proj1_sig ?τ = Nat₀ |- _ =>
        assert (τ = Nat) by (apply rtype_fequal; exact H); subst τ
      end.
      split; [assumption| ].
      intros cenv env Hc He.
      match goal with
      | H : nnrc_core_type _ τenv (nnrc_to_nnrc_base e') _ |- _ =>
        destruct (@typed_nnrc_yields_typed_data _ _ _ cenv env τenv e' Hc He H)
          as [d [Hd Hdt]]
      end.
      unfold nnrc_eval in *; simpl.
      rewrite Hd; simpl.
      destruct (data_type_Nat_inv Hdt) as [n Hn]; subst d; simpl.
      rewrite Z.add_0_r; reflexivity.
    - (* let *)
      apply some_lift in Hs; destruct Hs as [e2' Hs ?]; subst e'.
      simpl in Ht; inversion Ht; subst; clear Ht.
      match goal with
      | H : nnrc_core_type _ ((v,?τ)::_) _ _ |- _ =>
        destruct (IHe2 e2' ((v,τ)::τenv) Hs H) as [Ht2 Heq]
      end.
      split.
      + simpl; econstructor; eassumption.
      + intros cenv env Hc He.
        match goal with
        | H : nnrc_core_type _ τenv (nnrc_to_nnrc_base e1) ?τ |- _ =>
          destruct (@typed_nnrc_yields_typed_data _ _ _ cenv env τenv e1 Hc He H)
            as [d [Hd Hdt]]
        end.
        unfold nnrc_eval in *; simpl.
        rewrite Hd.
        apply Heq; [assumption| constructor; auto].
    - (* if *)
      destruct (nnrc_sum_tree e2) as [e2' | ] eqn:Hs2; try discriminate.
      destruct (nnrc_sum_tree e3) as [e3' | ] eqn:Hs3; try discriminate.
      inversion Hs; subst; clear Hs.
      simpl in Ht; inversion Ht; subst; clear Ht.
      destruct (IHe2 e2' τenv eq_refl) as [Ht2 Heq2]; [assumption| ].
      destruct (IHe3 e3' τenv eq_refl) as [Ht3 Heq3]; [assumption| ].
      split.
      + simpl; constructor; assumption.
      + intros cenv env Hc He.
        match goal with
        | H : nnrc_core_type _ τenv (nnrc_to_nnrc_base e1) ?τ |- _ =>
          destruct (@typed_nnrc_yields_typed_data _ _ _ cenv env τenv e1 Hc He H)
            as [d [Hd Hdt]]
        end.
        specialize (Heq2 cenv env Hc He).
        specialize (Heq3 cenv env Hc He).
        unfold nnrc_eval in *; simpl in *.
        rewrite Hd.
        destruct d; simpl; try reflexivity.
        destruct b; assumption.
    - (* either *)
      destruct (nnrc_sum_tree e2) as [el' | ] eqn:Hl; try discriminate.
      destruct (nnrc_sum_tree e3) as [er' | ] eqn:Hr; try discriminate.
      inversion Hs; subst; clear Hs.
      simpl in Ht; inversion Ht; subst; clear Ht.
      match goal with
      | H1 : nnrc_core_type _ ((v,?τl)::_) _ _,
        H2 : nnrc_core_type _ ((v0,?τr)::_) _ _ |- _ =>
        destruct (IHe2 el' ((v,τl)::τenv) eq_refl H1) as [Htl Heql];
          destruct (IHe3 er' ((v0,τr)::τenv) eq_refl H2) as [Htr Heqr]
      end.
      split.
      + simpl; econstructor; eassumption.
      + intros cenv env Hc He.
        match goal with
        | H : nnrc_core_type _ τenv (nnrc_to_nnrc_base e1) ?τ |- _ =>
          destruct (@typed_nnrc_yields_typed_data _ _ _ cenv env τenv e1 Hc He H)
            as [d [Hd Hdt]]
        end.
        unfold nnrc_eval in *; simpl.
        rewrite Hd.
        destruct (data_type_Either_inv Hdt)
          as [[dl [Hdl Hdlt]] | [dr [Hdr Hdrt]]]; subst d; simpl.
        * apply Heql; [assumption| constructor; auto].
        * apply Heqr; [assumption| constructor; auto].
  Qed.

  Lemma tnatsum_tree_fun_correctness (e:nnrc) :
    tnnrc_rewrites_to e (tnatsum_tree_fun e).
  Proof.
    destruct e; try reflexivity.
    destruct u; try reflexivity.
    unfold tnatsum_tree_fun.
    destruct (nnrc_sum_tree e) as [e' | ] eqn:Hs; try reflexivity.
    intros τcenv τenv τout Ht.
    unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst; clear Ht.
    match goal with
    | H : unary_op_type OpNatSum _ _ |- _ => inversion H; subst
    end.
    destruct (nnrc_sum_tree_correct τcenv e e' τenv Hs) as [Ht' Heq].
    - assumption.
    - split; assumption.
  Qed.

  Definition tnatsum_tree_step_correct
    := mkOptimizerStepModel tnatsum_tree_step tnatsum_tree_fun_correctness.

End TNNRCSumTree.
