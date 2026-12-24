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

(* This includes some rewrites/simplification rules for the Nested relational calculus *)

Require Import String.
Require Import Bool.
Require Import BinInt.
Require Import List.
Require Import ListSet.
Require Import Arith.
Require Import EquivDec.
Require Import Utils.
Require Import DataRuntime.
Require Import cNNRCRuntime.
Require Import NNRC.
Require Import cNNRCVars.
Require Import NNRCShadow.
Require Import NNRCEq.
Require Import NNRCRewriteUtil.

Section NNRCRewrite.
  Local Open Scope nnrc_scope.
  Context {fruntime:foreign_runtime}.

  (** [unshadow(e) ≡ᶜ e] *)
  Lemma nnrc_unshadow_preserves sep renamer avoid (e:nnrc) :
    nnrc_eq (unshadow sep renamer avoid e) e.
  Proof.
    unfold nnrc_eq.
    intros.
    simpl.
    apply nnrc_unshadow_eval.
  Qed.


  (** [{ a: e }.a ≡ e] *)
  Lemma dot_of_rec a (e:nnrc) :
    nnrc_eq (NNRCUnop (OpDot a) (NNRCUnop (OpRec a) e)) e.
  Proof.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval.
    simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e)); [|reflexivity]; simpl.
    unfold edot; simpl.
    destruct (string_eqdec a a); congruence.
  Qed.

  (** [nth [e] 0 ≡ left e] *)
  Lemma nth0_bag (e:nnrc) :
    nnrc_eq (NNRCBinop OpBagNth (NNRCUnop OpBag e) (NNRCConst (dnat 0)))
            (NNRCUnop OpLeft e).
  Proof.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval.
    simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e)); [|reflexivity]; simpl.
    reflexivity.
  Qed.

  (** [nth [] 0 ≡ none] *)
  Lemma nth0_nil :
    nnrc_eq (NNRCBinop OpBagNth (NNRCConst (dcoll nil)) (NNRCConst (dnat 0)))
            (NNRCConst dnone).
  Proof.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval.
    simpl.
    reflexivity.
  Qed.

  (** [s₁ ≠ s₂ → { s₁: e₁ } ⊗ { s₂: e₂ } ≡ [ { s₁: e₁ } ⊕ { s₂: e₂ } ]] *)
  Lemma nnrc_merge_concat_to_concat s1 s2 e1 e2:
    s1 <> s2 ->
    ‵[| (s1, e1)|] ⊗ ‵[| (s2, e2)|] ≡ᶜ ‵{|‵[| (s1, e1)|] ⊕ ‵[| (s2, e2)|]|}.
  Proof.
    red; intros; simpl.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); simpl; trivial.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e2)); simpl; trivial.
    unfold merge_bindings.
    simpl.
    unfold compatible_with; simpl.
    destruct (EquivDec.equiv_dec s1 s2); try congruence.
    simpl.
    reflexivity.
  Qed.

  (** [ { e | $x ∈ [] } ≡ [] ] *)
  Lemma for_nil x e :
    nnrc_eq (NNRCFor x ‵{||} e) ‵{||}.
  Proof.
    red; simpl; trivial.
  Qed.

  (** [ { e₂ | $x ∈ [ e₁ ] } ≡ let $x := e₁ in e₂ ] *)
  Lemma for_singleton_to_let x e1 e2:
    nnrc_eq (NNRCFor x (NNRCUnop OpBag e1) e2)
            (NNRCUnop OpBag (NNRCLet x e1 e2)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); simpl; trivial.
    match_destr.
  Qed.

  (** [ ♯flatten([]) ≡ [] ] *)
  Lemma flatten_nil_nnrc  :
    nnrc_eq (♯flatten(‵{||})) ‵{||}.
  Proof.
    red; simpl; trivial.
  Qed.

  (* {| e3 | $t2 ∈ ♯flatten({| e2 ? ‵{|ee|} : ‵{||} | $t1 ∈ e1 |}) |}
       ≡ ♯flatten({| e2 ? ‵{| LET $t2 := $t1 IN e3 ]|} : ‵{||} | $t1 ∈ e1 |}) *)

  Lemma map_sigma_fusion (e1 e2 e3:nnrc) ee (v1 v2:var) :
    ~ In v1 (nnrc_free_vars e3) ->
    nnrc_eq
      (NNRCFor v2 
              (NNRCUnop OpFlatten
                       (NNRCFor v1 e1
                               (NNRCIf e2 (NNRCUnop OpBag ee) (NNRCConst (dcoll nil)))))
              e3)
      (NNRCUnop OpFlatten
               (NNRCFor v1 e1
                       (NNRCIf e2
                              (NNRCUnop OpBag (NNRCLet v2 ee e3))
                              (NNRCConst (dcoll nil))))).
  Proof.
    intro notinfree.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); try reflexivity; simpl.
    destruct d; simpl; trivial.
    clear e1.
    repeat rewrite olift_lift.
    simpl.
    transitivity (
        lift dcoll
             (olift (fun c1 =>
        (lift_map
           (fun d1 : data => nnrc_core_eval h cenv ((v2, d1) :: env) (nnrc_to_nnrc_base e3))
           c1))
    (olift (fun x : list data => oflatten x)
      (lift_map
         (fun d1 : data =>
          olift
            (fun d : data =>
             match d with
             | dbool true =>
                 olift (fun d0 : data => Some (dcoll (d0 :: nil)))
                   (nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base ee))
             | dbool false => Some (dcoll nil)
             | _ => None
             end) (nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e2))) l)
                 ))).
    {
      match goal with
        [|- match (olift _ ?x) with | Some _ => _ | None => _ end = _] => destruct x 
      end; simpl; trivial.
      destruct (oflatten l0); simpl; trivial.
    }
    transitivity (
      lift dcoll
           (olift (fun x : list data => oflatten x)
    (lift_map
       (fun d1 : data =>
        olift
          (fun d : data =>
           match d with
           | dbool true =>
               olift (fun d0 : data => Some (dcoll (d0 :: nil)))
                 match nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base ee) with
                 | Some d0 =>
                     nnrc_core_eval h cenv ((v2, d0) :: (v1, d1) :: env)
                       (nnrc_to_nnrc_base e3)
                 | None => None
                 end
           | dbool false => Some (dcoll nil)
           | _ => None
           end) (nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e2))) l))).
    2: { idtac.
         match goal with
           [|- _ = olift _ ?x ] => destruct x 
         end; simpl; trivial.
         }
       f_equal.
    induction l; try reflexivity; simpl.
    destruct ((nnrc_core_eval h cenv ((v1, a) :: env) (nnrc_to_nnrc_base e2))); try reflexivity; simpl.
    destruct d; try reflexivity; simpl.
    destruct b; intros.
     - destruct ((nnrc_core_eval h cenv ((v1, a) :: env) (nnrc_to_nnrc_base ee)))
       ; simpl; trivial.
       rewrite oflatten_lift_cons_dcoll.
       rewrite olift_lift; simpl.
       replace (nnrc_core_eval h cenv ((v2, d) :: (v1, a) :: env) (nnrc_to_nnrc_base e3)) with
           (nnrc_core_eval h cenv ((v2, d) :: env) (nnrc_to_nnrc_base e3)).
       2: { idtac.
            apply nnrc_core_eval_lookup_equiv_on; trivial.
            red; simpl; intros.
            destruct (string_eqdec x v2); simpl; trivial.
            destruct (string_eqdec x v1); simpl; trivial.
            rewrite nnrc_to_nnrc_base_free_vars_same in notinfree.
            congruence.
            }
       destruct (nnrc_core_eval h cenv ((v2, d) :: env) (nnrc_to_nnrc_base e3))
        ; simpl; trivial
        ; [ | match goal with [|- olift _ ?x = _ ] => destruct x; simpl; trivial end].
        rewrite <- lift_olift.
        rewrite oflatten_lift_cons_dcoll.
        f_equal.
        match type of IHl with
        | ?x = _ => transitivity x
        end.
        + apply olift_ext; trivial.
        + rewrite IHl.
           apply olift_ext; trivial.
 - repeat (rewrite oflatten_lift_empty_dcoll).
   rewrite (olift_eta oflatten).
   rewrite IHl.
   rewrite <- (olift_eta oflatten).
   trivial.
            Qed.   

  (* {| e3 | $t2 ∈ ♯flatten({| e2 ? ‵{|ee|} : ‵{||} | $t1 ∈ e1 |}) |}
       ≡ ♯flatten({| e2 ? ‵{| LET $t1 := ee IN e3 ]|} : ‵{||} | $t1 ∈ e1 |}) *)

  Lemma map_sigma_fusion_samevar (e1 e2 e3:nnrc) e (v1:var) :
    nnrc_eq
      (NNRCFor v1 
              (NNRCUnop OpFlatten
                       (NNRCFor v1 e1
                               (NNRCIf e2 (NNRCUnop OpBag e) (NNRCConst (dcoll nil)))))
              e3)
      (NNRCUnop OpFlatten
               (NNRCFor v1 e1
                       (NNRCIf e2
                              (NNRCUnop OpBag (NNRCLet v1 e e3))
                              (NNRCConst (dcoll nil))))).
  Proof.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); try reflexivity; simpl.
    destruct d; simpl; trivial.
    clear e1.
    repeat rewrite olift_lift.
    simpl.
    transitivity (
        lift dcoll
             (olift (fun c1 =>
        (lift_map
           (fun d1 : data => nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e3))
           c1))
    (olift (fun x : list data => oflatten x)
      (lift_map
         (fun d1 : data =>
          olift
            (fun d : data =>
             match d with
             | dbool true =>
                 olift (fun d0 : data => Some (dcoll (d0 :: nil)))
                   (nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e))
             | dbool false => Some (dcoll nil)
             | _ => None
             end) (nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e2))) l)
                 ))).
    {
      match goal with
        [|- match (olift _ ?x) with | Some _ => _ | None => _ end = _] => destruct x 
      end; simpl; trivial.
      destruct (oflatten l0); simpl; trivial.
    }
    transitivity (
      lift dcoll
           (olift (fun x : list data => oflatten x)
    (lift_map
       (fun d1 : data =>
        olift
          (fun d : data =>
           match d with
           | dbool true =>
               olift (fun d0 : data => Some (dcoll (d0 :: nil)))
                 match nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e) with
                 | Some d0 =>
                     nnrc_core_eval h cenv ((v1, d0) :: (v1, d1) :: env)
                       (nnrc_to_nnrc_base e3)
                 | None => None
                 end
           | dbool false => Some (dcoll nil)
           | _ => None
           end) (nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e2))) l))).
    2: { idtac.
         match goal with
           [|- _ = olift _ ?x ] => destruct x 
         end; simpl; trivial.
         }
       f_equal.
    induction l; try reflexivity; simpl.
    destruct ((nnrc_core_eval h cenv ((v1, a) :: env) (nnrc_to_nnrc_base e2))); try reflexivity; simpl.
    destruct d; try reflexivity; simpl.
    destruct b; intros.
     - destruct ((nnrc_core_eval h cenv ((v1, a) :: env) (nnrc_to_nnrc_base e)))
       ; simpl; trivial.
       rewrite oflatten_lift_cons_dcoll.
       rewrite olift_lift; simpl.
       replace (nnrc_core_eval h cenv ((v1, d) :: (v1, a) :: env) (nnrc_to_nnrc_base e3)) with
           (nnrc_core_eval h cenv ((v1, d) :: env) (nnrc_to_nnrc_base e3)).
       2: { idtac.
            apply nnrc_core_eval_lookup_equiv_prop; trivial.
            red; simpl; intros.
            destruct (string_eqdec x v1); simpl; trivial.
            }
       destruct (nnrc_core_eval h cenv ((v1, d) :: env) (nnrc_to_nnrc_base e3))
        ; simpl; trivial
        ; [ | match goal with [|- olift _ ?x = _ ] => destruct x; simpl; trivial end].
        rewrite <- lift_olift.
        rewrite oflatten_lift_cons_dcoll.
        f_equal.
        match type of IHl with
        | ?x = _ => transitivity x
        end.
        + apply olift_ext; trivial.
        + rewrite IHl.
           apply olift_ext; trivial.
 - repeat (rewrite oflatten_lift_empty_dcoll).
   rewrite (olift_eta oflatten).
   rewrite IHl.
   rewrite <- (olift_eta oflatten).
   trivial.
            Qed. 


  Lemma for_over_if x e1 e2  e3 ebody :
    nnrc_eq (NNRCFor x (NNRCIf e1 e2 e3) ebody)
            (NNRCIf e1 (NNRCFor x e2 ebody)
                   (NNRCFor x e3 ebody)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); simpl; trivial.
    destruct d; simpl; trivial.
    destruct b; simpl; trivial.
  Qed.

  Lemma for_over_either_disjoint x e1 xl el xr er ebody:
    disjoint (xl::xr::nil) (nnrc_free_vars ebody) ->
    nnrc_eq (NNRCFor x (NNRCEither e1 xl el xr er) ebody)
            (NNRCEither e1
                       xl (NNRCFor x el ebody)
                       xr (NNRCFor x er ebody)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    apply disjoint_cons_inv1 in H.
    destruct H as [disj nin1].
    apply disjoint_cons_inv1 in disj.
    destruct disj as [_ nin2].
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); simpl; trivial.
    rewrite nnrc_to_nnrc_base_free_vars_same in nin2, nin1.
    destruct d; simpl; trivial;
      (destruct (equiv_dec (A:=string) xl xl); [|congruence]);
      match_case; simpl; intros; match_destr;
        f_equal;
      apply lift_map_ext; intros.
    - generalize (@nnrc_core_eval_remove_free_env _ h cenv ((x,x0)::nil) xl d env (nnrc_to_nnrc_base ebody)); simpl; intros re1; rewrite re1; trivial.
    - generalize (@nnrc_core_eval_remove_free_env _ h cenv ((x,x0)::nil) xr d env (nnrc_to_nnrc_base ebody)); simpl; intros re1; rewrite re1; trivial.
  Qed.

  Lemma nnrclet_rename e₁ e₂ x x' :
    ~ In x' (nnrc_free_vars e₂) ->
    ~ In x' (nnrc_bound_vars e₂) ->
    nnrc_eq (NNRCLet x e₁ e₂)
            (NNRCLet x' e₁ (nnrc_subst e₂ x (NNRCVar x'))).
  Proof.
    red; simpl; intros nfree nbound; intros.
    generalize (@nnrc_eval_cons_subst _ h cenv e₂ env x);
      unfold nnrc_eval; simpl; intros.
    match_destr.
    rewrite <- nnrc_to_nnrc_base_subst_comm; simpl.
    specialize (H1 d x' nfree nbound).
    rewrite <- nnrc_to_nnrc_base_subst_comm in H1. simpl in H1.
    rewrite H1.
    trivial.
  Qed.

   Lemma nnrcfor_rename e₁ e₂ x x' :
    ~ In x' (nnrc_free_vars e₂) ->
    ~ In x' (nnrc_bound_vars e₂) ->
    nnrc_eq (NNRCFor x e₁ e₂)
            (NNRCFor x' e₁ (nnrc_subst e₂ x (NNRCVar x'))).
  Proof.
    red; simpl; intros nfree nbound; intros.
    generalize (@nnrc_eval_cons_subst _ h cenv e₂ env x);
      unfold nnrc_eval; simpl; intros.
    do 2 match_destr.
    f_equal.
    apply lift_map_ext; intros dd inn.
    rewrite <- nnrc_to_nnrc_base_subst_comm; simpl.
    specialize (H1 dd x' nfree nbound).
    rewrite <- nnrc_to_nnrc_base_subst_comm in H1. simpl in H1.
    rewrite H1.
    trivial.
  Qed.

  Lemma nnrceither_rename_l e1 xl el xr er xl' :
    ~ In xl' (nnrc_free_vars el) ->
    ~ In xl' (nnrc_bound_vars el) ->
    nnrc_eq (NNRCEither e1 xl el xr er)
            (NNRCEither e1 xl' (nnrc_subst el xl (NNRCVar xl')) xr er).
  Proof.
    red; simpl; intros nfree nbound; intros.
    generalize (@nnrc_eval_cons_subst _ h cenv el env xl);
      unfold nnrc_eval; simpl; intros.
    do 2 match_destr.
    rewrite <- nnrc_to_nnrc_base_subst_comm; simpl.
    specialize (H1 d xl' nfree nbound).
    rewrite <- nnrc_to_nnrc_base_subst_comm in H1. simpl in H1.
    rewrite H1.
    trivial.
  Qed.

  Lemma nnrceither_rename_r e1 xl el xr er xr' :
    ~ In xr' (nnrc_free_vars er) ->
    ~ In xr' (nnrc_bound_vars er) ->
    nnrc_eq (NNRCEither e1 xl el xr er)
                (NNRCEither e1 xl el xr' (nnrc_subst er xr (NNRCVar xr'))).
  Proof.
    red; simpl; intros nfree nbound; intros.
    generalize (@nnrc_eval_cons_subst _ h cenv er env xr);
      unfold nnrc_eval; simpl; intros.
    unfold nnrc_eval; simpl.
    do 2 match_destr.
    rewrite <- nnrc_to_nnrc_base_subst_comm; simpl.
    specialize (H1 d xr' nfree nbound).
    rewrite <- nnrc_to_nnrc_base_subst_comm in H1. simpl in H1.
    rewrite H1.
    trivial.
  Qed.

  Lemma for_over_either sep x e1 xl el xr er ebody:
    nnrc_eq (NNRCFor x (NNRCEither e1 xl el xr er) ebody)
            (    let xl' := really_fresh_in_ext sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody in
                 let xr' := really_fresh_in_ext sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody in
              (NNRCEither e1
                       xl' (NNRCFor x (nnrc_subst el xl (NNRCVar xl')) ebody)
                       xr' (NNRCFor x (nnrc_subst er xr (NNRCVar xr')) ebody))).
  Proof.
    simpl.
    transitivity (NNRCFor x (NNRCEither e1
                                       (really_fresh_in_ext sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)
                                       (nnrc_subst el xl (NNRCVar (really_fresh_in_ext sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)))
                                       (really_fresh_in_ext sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)
                                       (nnrc_subst er xr (NNRCVar (really_fresh_in_ext sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)))) ebody).
    - rewrite <- nnrceither_rename_l; simpl.
      rewrite <- nnrceither_rename_r; simpl.
      reflexivity.
      + intro inn.
        assert (inn2:In (really_fresh_in_ext sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)
                    (nnrc_free_vars er ++ nnrc_bound_vars er))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
      + intro inn.
        assert (inn2:In (really_fresh_in_ext sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)
                    (nnrc_free_vars er ++ nnrc_bound_vars er))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
      + intro inn.
        assert (inn2:In (really_fresh_in_ext sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)
                    (nnrc_free_vars el ++ nnrc_bound_vars el))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
      + intro inn.
        assert (inn2:In (really_fresh_in_ext sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)
                    (nnrc_free_vars el ++ nnrc_bound_vars el))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
    - assert ((nnrc_free_vars ebody) =
              (nnrc_free_vars (nnrc_to_nnrc_base ebody))).
      apply nnrc_to_nnrc_base_free_vars_same.
      apply for_over_either_disjoint.
      red; simpl; intuition; subst.
      rewrite H in H1.
      revert H1.
      apply really_fresh_from_free_ext; intros.
      rewrite H in H1.
      revert H1.
      apply really_fresh_from_free_ext; intros.
  Qed.

  Lemma nnrcunop_over_either op e1 xl el xr er:
    nnrc_eq (NNRCUnop op (NNRCEither e1 xl el xr er))
                (NNRCEither e1 xl (NNRCUnop op el) xr (NNRCUnop op er)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    repeat match_destr.
  Qed.

  Lemma nnrcunop_over_if op e1 e2 e3:
    nnrc_eq (NNRCUnop op (NNRCIf e1 e2 e3))
                (NNRCIf e1 (NNRCUnop op e2) (NNRCUnop op e3)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); simpl; trivial.
    repeat match_destr.
  Qed.

  Lemma nnrcbinop_over_if_left op e1 e2 e3 e:
    nnrc_eq (NNRCBinop op (NNRCIf e1 e2 e3) e)
                (NNRCIf e1 (NNRCBinop op e2 e) (NNRCBinop op e3 e)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); simpl; trivial.
    repeat match_destr.
  Qed.

  Lemma nnrcbinop_over_let_left op x e1 e2 e:
    ~ In x (nnrc_free_vars e) ->
    nnrc_eq (NNRCBinop op (NNRCLet x e1 e2) e)
                (NNRCLet x e1 (NNRCBinop op e2 e)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); simpl; trivial.
    assert (nnrc_core_eval h cenv ((x, d) :: env) (nnrc_to_nnrc_base e) =
            nnrc_core_eval h cenv env (nnrc_to_nnrc_base e)) as Heq.
    - generalize (@nnrc_core_eval_remove_free_env _ h cenv nil x d env (nnrc_to_nnrc_base e)); intros.
      simpl in H2.
      apply H2.
      rewrite nnrc_to_nnrc_base_free_vars_same in H.
      assumption.
    - rewrite Heq; clear Heq.
      repeat match_destr.
      reflexivity.
  Qed.

  (* ♯flatten({ e1 ? { $t1 } : {} | $t1 ∈ { e2 } }) ≡ LET $t1 := e2 IN e1 ? { $t1 } : {} *)

  Lemma sigma_to_if (e1 e2:nnrc) (v:var) :
    nnrc_eq
      (NNRCUnop OpFlatten
                (NNRCFor v (NNRCUnop OpBag e2)
                         (NNRCIf e1
                                 (NNRCUnop OpBag (NNRCVar v))
                                 (NNRCConst (dcoll nil)))))
      (NNRCLet v e2 (NNRCIf e1 (NNRCUnop OpBag (NNRCVar v)) (NNRCConst (dcoll nil)))).
  Proof.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e2)); try reflexivity; simpl.
    dest_eqdec; try congruence.
    destruct (nnrc_core_eval h cenv ((v,d) :: env) (nnrc_to_nnrc_base e1)); try reflexivity; simpl.
    destruct d0; try reflexivity; simpl.
    destruct b; reflexivity.
  Qed.

  Lemma unshadow_free_vars sep renamer (x:var) (e:nnrc):
    In x (nnrc_free_vars (unshadow sep renamer nil e)) -> In x (nnrc_free_vars e).
  Proof.
    rewrite unshadow_nnrc_free_vars.
    intros; assumption.
  Qed.

  (** optimizations for record projection *)
  Lemma nnrcproject_over_concat sl p1 p2 :
    π[sl](p1 ⊕ p2)
          ≡ᶜ π[sl](p1) ⊕ π[sl](p2).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base p2));
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base p1)); simpl.
    - destruct d; destruct d0; simpl; trivial.
      rewrite rproject_rec_sort_commute, rproject_app.
      trivial.
    - trivial.
    - destruct d; simpl; trivial.
    - trivial.
  Qed.

  Lemma nnrcproject_over_const sl l :
    π[sl](NNRCConst (drec l)) ≡ᶜ NNRCConst (drec (rproject l sl)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    rewrite rproject_rec_sort_commute.
    rewrite rproject_map_fst_same; intuition.
  Qed.
  
  Lemma nnrcproject_over_rec_in sl s p :
    In s sl ->
    π[sl](‵[| (s, p) |]) ≡ᶜ ‵[| (s, p) |].
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base p)); simpl; trivial.
    destruct (in_dec string_dec s sl); intuition.
  Qed.

  Lemma nnrcproject_over_nnrcproject sl1 sl2 p :
    π[sl1](π[sl2](p)) ≡ᶜ π[set_inter string_dec sl2 sl1](p).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base p)); simpl; trivial.
    destruct d; simpl; trivial.
    rewrite rproject_rproject.
    trivial.
  Qed.

  Lemma nnrcproject_over_either sl p xl xr p1 p2 :
    π[sl](NNRCEither p xl p1 xr p2) ≡ᶜ NNRCEither p xl (π[sl](p1)) xr (π[sl](p2)).
  Proof.
    red; simpl; intros.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base p)); simpl; trivial.
    destruct d; simpl; trivial.
  Qed.

  (* { e₃ | $v₂ ∈ { e₂ | $v₁ ∈ e₁ } } ≡ { let $v₂ := e₂ in e₃ | $v₁ ∈ e₁ } *)
  Lemma nnrcloop_fusion (v1 v2:var) (e1 e2 e3:nnrc) :
    ~ In v1 (nnrc_free_vars e3) ->
    nnrc_eq
      (NNRCFor v2 (NNRCFor v1 e1 e2) e3)
      (NNRCFor v1 e1
               (NNRCLet v2 e2 e3)).
  Proof.
    intro notinfree.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); try reflexivity; simpl.
    destruct d; simpl; trivial.
    clear e1.
    unfold lift in *.
    induction l; intros; simpl in *; [reflexivity| ].
    destruct (nnrc_core_eval h cenv ((v1, a) :: env) (nnrc_to_nnrc_base e2)); try reflexivity; simpl.
    
    case_eq (lift_map
               (fun d1 : data => nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e2)) l); case_eq (lift_map
             (fun d1 : data =>
              match nnrc_core_eval h cenv ((v1, d1) :: env) (nnrc_to_nnrc_base e2) with
              | Some d0 =>
                  nnrc_core_eval h cenv ((v2, d0) :: (v1, d1) :: env) (nnrc_to_nnrc_base e3)
              | None => None
              end) l);
    intros; rewrite H0 in *; rewrite H1 in *; simpl in *; clear H0 H1.
    - case_eq
        (lift_map
           (fun d1 : data =>
              nnrc_core_eval h cenv ((v2, d1) :: env) (nnrc_to_nnrc_base e3)) l1);
        intros; rewrite H0 in *; simpl in *; [|congruence].
      inversion IHl.
      replace (nnrc_core_eval h cenv ((v2, d) :: (v1, a) :: env) (nnrc_to_nnrc_base e3)) with
          (nnrc_core_eval h cenv ((v2, d) :: env) (nnrc_to_nnrc_base e3)).
      2: { idtac.
           apply nnrc_core_eval_lookup_equiv_on; trivial.
           red; simpl; intros.
           destruct (string_eqdec x v2); simpl; trivial.
           destruct (string_eqdec x v1); simpl; trivial.
           rewrite nnrc_to_nnrc_base_free_vars_same in notinfree.
           congruence.
      }
      reflexivity.
    - case_eq
        (lift_map
           (fun d1 : data =>
              nnrc_core_eval h cenv ((v2, d1) :: env) (nnrc_to_nnrc_base e3)) l0);
        intros; rewrite H0 in *; simpl in *; [congruence| ].
      replace (nnrc_core_eval h cenv ((v2, d) :: (v1, a) :: env) (nnrc_to_nnrc_base e3)) with
          (nnrc_core_eval h cenv ((v2, d) :: env) (nnrc_to_nnrc_base e3)).
      2: { idtac.
           apply nnrc_core_eval_lookup_equiv_on; trivial.
           red; simpl; intros.
           destruct (string_eqdec x v2); simpl; trivial.
           destruct (string_eqdec x v1); simpl; trivial.
           rewrite nnrc_to_nnrc_base_free_vars_same in notinfree.
           congruence.
      }
      reflexivity.
    - congruence.
    - destruct (nnrc_core_eval h cenv ((v2, d) :: (v1, a) :: env) (nnrc_to_nnrc_base e3));
        reflexivity.
  Qed.

  (** Pushing a test into the tree of its condition.

      A condition that is a tree of [if], [either] and [let] is a test at each
      of its leaves. [nnrc_if_tree_push t a b] is [t] in which each leaf [l]
      is replaced by [if l then a else b], a constant leaf picking its branch
      directly. *)
  Fixpoint nnrc_if_tree_push (t a b:nnrc) : nnrc :=
    match t with
    | NNRCConst (dbool true) => a
    | NNRCConst (dbool false) => b
    | NNRCIf c x y => NNRCIf c (nnrc_if_tree_push x a b) (nnrc_if_tree_push y a b)
    | NNRCEither s xl p xr q =>
      NNRCEither s xl (nnrc_if_tree_push p a b) xr (nnrc_if_tree_push q a b)
    | NNRCLet x e p => NNRCLet x e (nnrc_if_tree_push p a b)
    | l => NNRCIf l a b
    end.

  (** The number of copies of the then branch and of the else branch that
      [nnrc_if_tree_push] makes. *)
  Fixpoint nnrc_if_tree_leaves (t:nnrc) : nat * nat :=
    match t with
    | NNRCConst (dbool true) => (1, 0)
    | NNRCConst (dbool false) => (0, 1)
    | NNRCIf _ x y
    | NNRCEither _ _ x _ y =>
      (fst (nnrc_if_tree_leaves x) + fst (nnrc_if_tree_leaves y),
       snd (nnrc_if_tree_leaves x) + snd (nnrc_if_tree_leaves y))
    | NNRCLet _ _ p => nnrc_if_tree_leaves p
    | _ => (1, 1)
    end.

  (** The variables bound above the leaves of the tree. *)
  Fixpoint nnrc_if_tree_binders (t:nnrc) : list var :=
    match t with
    | NNRCIf _ x y => nnrc_if_tree_binders x ++ nnrc_if_tree_binders y
    | NNRCEither _ xl p xr q =>
      xl :: xr :: nnrc_if_tree_binders p ++ nnrc_if_tree_binders q
    | NNRCLet x _ p => x :: nnrc_if_tree_binders p
    | _ => nil
    end.

  Definition nnrc_if_tree_root (t:nnrc) : bool :=
    match t with
    | NNRCIf _ _ _
    | NNRCEither _ _ _ _ _
    | NNRCLet _ _ _ => true
    | _ => false
    end.

  (** Expressions that are cheap to copy. *)
  Definition nnrc_if_tree_small (e:nnrc) : bool :=
    match e with
    | NNRCVar _
    | NNRCConst _
    | NNRCUnop _ (NNRCVar _)
    | NNRCUnop _ (NNRCConst _) => true
    | _ => false
    end.

  (** A test on a variable that is not bound above the leaves of the tree. *)
  Lemma nnrc_if_tree_binders_fresh t a b :
    existsb (fun v => if in_dec string_dec v (nnrc_free_vars a ++ nnrc_free_vars b)
                      then true else false)
            (nnrc_if_tree_binders t) = false ->
    forall v, In v (nnrc_if_tree_binders t) ->
              ~ In v (nnrc_free_vars a) /\ ~ In v (nnrc_free_vars b).
  Proof.
    intros Hex v Hv.
    assert (nin: ~ In v (nnrc_free_vars a ++ nnrc_free_vars b)).
    { intros isin.
      assert (E: existsb (fun v => if in_dec string_dec v (nnrc_free_vars a ++ nnrc_free_vars b)
                                   then true else false)
                         (nnrc_if_tree_binders t) = true).
      { apply existsb_exists; exists v; split; trivial.
        destruct (in_dec string_dec v (nnrc_free_vars a ++ nnrc_free_vars b)); tauto. }
      congruence. }
    split; intros isin; apply nin; apply in_or_app; auto.
  Qed.

  (** [if t then a else b ≡ push t a b], when no variable bound above the
      leaves of [t] is free in [a] or in [b]. *)
  Lemma nnrc_if_tree_push_eq t a b :
    (forall v, In v (nnrc_if_tree_binders t) ->
               ~ In v (nnrc_free_vars a) /\ ~ In v (nnrc_free_vars b)) ->
    nnrc_eq (NNRCIf t a b) (nnrc_if_tree_push t a b).
  Proof.
    intros Hfresh h cenv env _ _.
    revert env Hfresh.
    assert (Hdrop: forall x d env e,
               ~ In x (nnrc_free_vars e) ->
               @nnrc_eval _ h cenv ((x,d)::env) e = @nnrc_eval _ h cenv env e).
    { intros x d env e nin.
      exact (@nnrc_eval_remove_free_env _ h cenv nil x d env e nin). }
    unfold nnrc_eval in *.
    induction t; intros env Hfresh; try reflexivity.
    - destruct d; try reflexivity.
      destruct b0; reflexivity.
    - (* let *)
      simpl in *.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t1)) as [d| ]; trivial.
      destruct (Hfresh v (or_introl eq_refl)) as [nina ninb].
      rewrite <- IHt2 by (intros; apply Hfresh; auto).
      simpl.
      rewrite (Hdrop v d env a nina), (Hdrop v d env b ninb).
      reflexivity.
    - (* if *)
      simpl in *.
      rewrite <- IHt2 by (intros; apply Hfresh; apply in_or_app; auto).
      rewrite <- IHt3 by (intros; apply Hfresh; apply in_or_app; auto).
      simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t1)) as [d| ]; trivial.
      destruct d; trivial.
      destruct b0; reflexivity.
    - (* either *)
      simpl in *.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t1)) as [d| ]; trivial.
      destruct d as [| | | | | | | d| d| | ]; trivial.
      + destruct (Hfresh v (or_introl eq_refl)) as [nina ninb].
        rewrite <- IHt2
          by (intros; apply Hfresh; right; right; apply in_or_app; auto).
        simpl.
        rewrite (Hdrop v d env a nina), (Hdrop v d env b ninb).
        reflexivity.
      + destruct (Hfresh v0 (or_intror (or_introl eq_refl))) as [nina ninb].
        rewrite <- IHt3
          by (intros; apply Hfresh; right; right; apply in_or_app; auto).
        simpl.
        rewrite (Hdrop v0 d env a nina), (Hdrop v0 d env b ninb).
        reflexivity.
  Qed.

  (** ** Splitting a let-bound record into one let per field

      [let x = [f₁:v₁] ⊕ … ⊕ [fₙ:vₙ] in e ≡ let x₁ = v₁ in … let xₙ = vₙ in e[x.fᵢ := xᵢ]] *)

  (** The fields of a tree of record constructions, from left to right. *)
  Fixpoint nnrc_rec_tree_fields (e:nnrc) : option (list (string * nnrc)) :=
    match e with
    | NNRCBinop OpRecConcat e1 e2 =>
      match nnrc_rec_tree_fields e1, nnrc_rec_tree_fields e2 with
      | Some l1, Some l2 => Some (l1 ++ l2)
      | _, _ => None
      end
    | NNRCUnop (OpRec f) e1 => Some ((f, e1) :: nil)
    | _ => None
    end.

  (** A variable for each field, distinct from each other and from [avoid].

      The names are built from [x] only: field names are arbitrary strings,
      which may not be usable in a variable name of the generated code. *)
  Fixpoint let_rec_fields_names (x:var) (avoid:list var) (fields:list string)
    : list (string * var) :=
    match fields with
    | nil => nil
    | f :: rest =>
      let v := fresh_var_from "$" x avoid in
      (f, v) :: let_rec_fields_names x (v :: avoid) rest
    end.

  (** [nnrc_dots_to_vars x names e] replaces in [e] every [x.f] by the variable
      of [f] in [names]. It fails if [x] is used in any other way, or if a
      variable of [names] is bound in [e]. *)
  Fixpoint nnrc_dots_to_vars (x:var) (names:list (string * var)) (e:nnrc)
    : option nnrc :=
    let under (y:var) (b:nnrc) (b':option nnrc) : option nnrc :=
        if string_dec y x then Some b
        else if in_dec string_dec y (map snd names) then None
             else b'
    in
    match e with
    | NNRCGetConstant _ => Some e
    | NNRCVar y => if string_dec y x then None else Some e
    | NNRCConst _ => Some e
    | NNRCBinop b e1 e2 =>
      match nnrc_dots_to_vars x names e1, nnrc_dots_to_vars x names e2 with
      | Some e1', Some e2' => Some (NNRCBinop b e1' e2')
      | _, _ => None
      end
    | NNRCUnop u e1 =>
      match u, e1 with
      | OpDot f, NNRCVar y =>
        if string_dec y x
        then lift NNRCVar (assoc_lookupr string_dec names f)
        else Some e
      | _, _ => lift (NNRCUnop u) (nnrc_dots_to_vars x names e1)
      end
    | NNRCLet y e1 e2 =>
      match nnrc_dots_to_vars x names e1,
            under y e2 (nnrc_dots_to_vars x names e2) with
      | Some e1', Some e2' => Some (NNRCLet y e1' e2')
      | _, _ => None
      end
    | NNRCFor y e1 e2 =>
      match nnrc_dots_to_vars x names e1,
            under y e2 (nnrc_dots_to_vars x names e2) with
      | Some e1', Some e2' => Some (NNRCFor y e1' e2')
      | _, _ => None
      end
    | NNRCIf e1 e2 e3 =>
      match nnrc_dots_to_vars x names e1, nnrc_dots_to_vars x names e2,
            nnrc_dots_to_vars x names e3 with
      | Some e1', Some e2', Some e3' => Some (NNRCIf e1' e2' e3')
      | _, _, _ => None
      end
    | NNRCEither ed xl el xr er =>
      match nnrc_dots_to_vars x names ed,
            under xl el (nnrc_dots_to_vars x names el),
            under xr er (nnrc_dots_to_vars x names er) with
      | Some ed', Some el', Some er' => Some (NNRCEither ed' xl el' xr er')
      | _, _, _ => None
      end
    | NNRCGroupBy _ _ e1 =>
      if in_dec string_dec x (nnrc_free_vars e1) then None else Some e
    end.

  (** [let v₁ = e₁ in … let vₙ = eₙ in body] *)
  Definition let_rec_fields_lets (bindings:list (var * nnrc)) (body:nnrc) : nnrc :=
    fold_right (fun ve acc => NNRCLet (fst ve) (snd ve) acc) body bindings.

  (** *** Correctness of the splitting *)

  (** The new variables: one per field, pairwise distinct and not in [avoid]. *)
  Lemma let_rec_fields_names_spec x avoid fields :
    exists vs,
      let_rec_fields_names x avoid fields = combine fields vs
      /\ length vs = length fields
      /\ NoDup vs
      /\ (forall v, In v vs -> ~ In v avoid).
  Proof.
    revert avoid; induction fields as [|f rest IH]; intros avoid; simpl.
    - exists nil; simpl; repeat split; auto using NoDup_nil.
    - set (w := fresh_var_from "$" x avoid).
      destruct (IH (w :: avoid)) as [vs [E [L [ND F]]]].
      exists (w :: vs); cbn [length combine]; rewrite L; repeat split; [ f_equal; exact E | | ].
      + constructor; trivial.
        intros inn; apply (F w inn); simpl; auto.
      + intros v [<-|inn].
        * apply fresh_var_from_fresh.
        * intros inn2; apply (F v inn); simpl; auto.
  Qed.

  Lemma let_rec_fields_domain_combine {A B} (l1:list A) (l2:list B) :
    length l2 = length l1 -> domain (combine l1 l2) = l1.
  Proof.
    revert l2; induction l1; intros [|b l2]; simpl; intros; try discriminate; trivial.
    f_equal; auto.
  Qed.

  Lemma let_rec_fields_codomain_combine {A B} (l1:list A) (l2:list B) :
    length l2 = length l1 -> map snd (combine l1 l2) = l2.
  Proof.
    revert l2; induction l1; intros [|b l2]; simpl; intros; try discriminate; trivial.
    f_equal; auto.
  Qed.

  Lemma let_rec_fields_combine_app {A B} (l1 l2:list A) (m1 m2:list B) :
    length l1 = length m1 ->
    combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
  Proof.
    revert m1; induction l1; intros [|b m1]; simpl; intros; try discriminate; trivial.
    f_equal; auto.
  Qed.

  Lemma let_rec_fields_lift_map_app {A B} (f:A->option B) l1 l2 :
    lift_map f (l1 ++ l2)
    = match lift_map f l1, lift_map f l2 with
      | Some d1, Some d2 => Some (d1 ++ d2)
      | _, _ => None
      end.
  Proof.
    induction l1; simpl.
    - destruct (lift_map f l2); trivial.
    - destruct (f a); trivial.
      rewrite IHl1.
      destruct (lift_map f l1); trivial.
      destruct (lift_map f l2); trivial.
  Qed.

  Lemma let_rec_fields_lift_map_length {A B} (f:A->option B) l l' :
    lift_map f l = Some l' -> length l' = length l.
  Proof.
    revert l'; induction l; simpl; intros l' H.
    - inversion H; reflexivity.
    - destruct (f a); [ | discriminate ].
      destruct (lift_map f l); simpl in H; [ | discriminate ].
      inversion H; simpl; f_equal; auto.
  Qed.

  Lemma let_rec_fields_lift_map_map {A B C} (g:A->B) (f:B->option C) l :
    lift_map f (map g l) = lift_map (fun a => f (g a)) l.
  Proof.
    induction l; simpl; trivial.
    rewrite IHl; reflexivity.
  Qed.

  (** A free variable of a leaf of a record tree is free in the tree. *)
  Lemma nnrc_rec_tree_free_vars t fields :
    nnrc_rec_tree_fields t = Some fields ->
    forall v e, In e (map snd fields) -> In v (nnrc_free_vars e) ->
                In v (nnrc_free_vars t).
  Proof.
    revert fields; induction t; intros fields H z e ine inv;
      simpl in H; try discriminate.
    - destruct b; try discriminate.
      destruct (nnrc_rec_tree_fields t1) as [l1| ]; [ | discriminate ].
      destruct (nnrc_rec_tree_fields t2) as [l2| ]; [ | discriminate ].
      inversion H; subst; clear H.
      rewrite map_app, in_app_iff in ine.
      simpl; rewrite in_app_iff.
      destruct ine as [ine|ine].
      + left; eapply IHt1; eauto.
      + right; eapply IHt2; eauto.
    - destruct u; try discriminate.
      inversion H; subst; clear H.
      destruct ine as [<-|[]]; trivial.
  Qed.

  (** The value of a field and of its variable are the same. *)
  Lemma let_rec_fields_combine_lookup {A} (fs:list string) (vs:list var) (ds:list A) f v :
    length vs = length fs -> length ds = length fs ->
    In (f, v) (combine fs vs) ->
    exists d, In (f, d) (combine fs ds) /\ In (v, d) (combine vs ds).
  Proof.
    revert vs ds; induction fs as [|a fs IH]; intros [|b vs] [|c ds]; simpl;
      intros L1 L2 inn; try discriminate; try tauto.
    destruct inn as [eqq|inn].
    - inversion eqq; subst; exists c; auto.
    - destruct (IH vs ds) as [d [I1 I2]]; auto; exists d; auto.
  Qed.

  Lemma let_rec_fields_env_lookup {A} (fs:list string) (vs:list var) (ds:list A) f v
        (dec:forall a b:string, {a = b} + {a <> b}) :
    NoDup fs -> NoDup vs -> length vs = length fs -> length ds = length fs ->
    assoc_lookupr string_dec (combine fs vs) f = Some v ->
    exists d, assoc_lookupr dec (combine fs ds) f = Some d
              /\ lookup equiv_dec (rev (combine vs ds)) v = Some d.
  Proof.
    intros NDf NDv L1 L2 H.
    apply assoc_lookupr_in in H.
    destruct (let_rec_fields_combine_lookup fs vs ds f v L1 L2 H) as [d [I1 I2]].
    exists d; split.
    - apply in_assoc_lookupr_nodup; trivial.
      rewrite let_rec_fields_domain_combine; auto.
    - apply in_lookup_nodup.
      + unfold domain; rewrite map_rev.
        apply NoDup_rev.
        change (NoDup (domain (combine vs ds))).
        rewrite let_rec_fields_domain_combine; [trivial|congruence].
      + rewrite <- in_rev; trivial.
  Qed.

  Lemma let_rec_fields_news_domain {A} (vs:list var) (ds:list A) v :
    In v (domain (rev (combine vs ds))) -> In v vs.
  Proof.
    unfold domain; rewrite map_rev, <- in_rev.
    rewrite in_map_iff; intros [[a b] [<- inn]].
    apply in_combine_l in inn; trivial.
  Qed.

  (** [x] is no longer free after the replacement. *)
  Lemma nnrc_dots_to_vars_not_free x names e e' :
    ~ In x (map snd names) ->
    nnrc_dots_to_vars x names e = Some e' ->
    ~ In x (nnrc_free_vars e').
  Proof.
    intros Hx; revert e'; induction e; intros e' H; simpl in H.
    - inversion H; simpl; auto.
    - destruct (string_dec v x); [ discriminate | ].
      inversion H; simpl; intuition.
    - inversion H; simpl; auto.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [|discriminate].
      destruct (nnrc_dots_to_vars x names e2) eqn:E2; [|discriminate].
      inversion H; subst; simpl; rewrite in_app_iff.
      specialize (IHe1 _ eq_refl); specialize (IHe2 _ eq_refl); tauto.
    - assert (Hrec: lift (NNRCUnop u) (nnrc_dots_to_vars x names e) = Some e' ->
                    ~ In x (nnrc_free_vars e')).
      { destruct (nnrc_dots_to_vars x names e); simpl; [|discriminate].
        intros HH; inversion HH; subst; simpl; auto. }
      destruct u; auto.
      destruct e; auto.
      destruct (string_dec v x).
      + destruct (assoc_lookupr string_dec names s) eqn:E; simpl in H; [|discriminate].
        inversion H; subst; simpl.
        intros [<-|[]]; apply Hx.
        apply assoc_lookupr_in in E.
        apply (in_map snd) in E; trivial.
      + inversion H; subst; simpl; intuition.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [|discriminate].
      specialize (IHe1 _ eq_refl).
      destruct (string_dec v x).
      + inversion H; subst; simpl; rewrite in_app_iff.
        intros [?|inn]; [tauto| ].
        apply remove_inv in inn; tauto.
      + destruct (in_dec string_dec v (map snd names)); [ discriminate | ].
        destruct (nnrc_dots_to_vars x names e2) eqn:E2; [|discriminate].
        inversion H; subst; simpl; rewrite in_app_iff.
        intros [?|inn]; [tauto| ].
        apply remove_inv in inn; destruct (IHe2 _ eq_refl); tauto.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [|discriminate].
      specialize (IHe1 _ eq_refl).
      destruct (string_dec v x).
      + inversion H; subst; simpl; rewrite in_app_iff.
        intros [?|inn]; [tauto| ].
        apply remove_inv in inn; tauto.
      + destruct (in_dec string_dec v (map snd names)); [ discriminate | ].
        destruct (nnrc_dots_to_vars x names e2) eqn:E2; [|discriminate].
        inversion H; subst; simpl; rewrite in_app_iff.
        intros [?|inn]; [tauto| ].
        apply remove_inv in inn; destruct (IHe2 _ eq_refl); tauto.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [|discriminate].
      destruct (nnrc_dots_to_vars x names e2) eqn:E2; [|discriminate].
      destruct (nnrc_dots_to_vars x names e3) eqn:E3; [|discriminate].
      inversion H; subst; simpl; rewrite !in_app_iff.
      specialize (IHe1 _ eq_refl); specialize (IHe2 _ eq_refl);
        specialize (IHe3 _ eq_refl); tauto.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [|discriminate].
      specialize (IHe1 _ eq_refl).
      match type of H with
      | match ?a with _ => _ end = _ => destruct a as [el| ] eqn:El; [|discriminate]
      end.
      match type of H with
      | match ?a with _ => _ end = _ => destruct a as [er| ] eqn:Er; [|discriminate]
      end.
      inversion H; subst; simpl; rewrite !in_app_iff.
      assert (Hl: ~ In x (remove string_eqdec v (nnrc_free_vars el))).
      { intros inn; apply remove_inv in inn; destruct inn as [inn ne].
        destruct (string_dec v x); [congruence| ].
        destruct (in_dec string_dec v (map snd names)); [ discriminate | ].
        apply (IHe2 _ El); trivial. }
      assert (Hr: ~ In x (remove string_eqdec v0 (nnrc_free_vars er))).
      { intros inn; apply remove_inv in inn; destruct inn as [inn ne].
        destruct (string_dec v0 x); [congruence| ].
        destruct (in_dec string_dec v0 (map snd names)); [ discriminate | ].
        apply (IHe3 _ Er); trivial. }
      tauto.
    - destruct (in_dec string_dec x (nnrc_free_vars e)); [ discriminate | ].
      inversion H; subst; simpl; trivial.
  Qed.

  Lemma let_rec_fields_eval_remove h cenv (l1 news env:bindings) e :
    (forall v, In v (domain news) -> ~ In v (nnrc_free_vars e)) ->
    @nnrc_eval _ h cenv (l1 ++ news ++ env) e = @nnrc_eval _ h cenv (l1 ++ env) e.
  Proof.
    induction news as [|[v d] news IH]; intros H; trivial.
    simpl app.
    rewrite (@nnrc_eval_remove_free_env _ h cenv l1 v d).
    - apply IH; intros; apply H; simpl; auto.
    - apply H; simpl; auto.
  Qed.
  Lemma let_rec_fields_lookup_app {A} (dec:forall a b:string, {a = b} + {a <> b})
        (l1 l2:list (string*A)) v :
    ~ In v (domain l1) -> lookup dec (l1 ++ l2) v = lookup dec l2 v.
  Proof.
    induction l1 as [|[w a] l1 IH]; simpl; intros H; trivial.
    destruct (dec v w); [ | apply IH; tauto ].
    elim H; left; symmetry; assumption.
  Qed.

  Lemma let_rec_fields_lookup_app_some {A} (dec:forall a b:string, {a = b} + {a <> b})
        (l1 l2:list (string*A)) v d :
    lookup dec l1 v = Some d -> lookup dec (l1 ++ l2) v = Some d.
  Proof.
    induction l1 as [|[w a] l1 IH]; simpl; intros H; [ discriminate | ].
    destruct (dec v w); auto.
  Qed.

  (** The replacement keeps the value, when the new variables hold the fields
      of the record bound to [x]. *)
  Lemma nnrc_dots_to_vars_eval h cenv x names e e' news env r :
    ~ In x (map snd names) ->
    nnrc_dots_to_vars x names e = Some e' ->
    (forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e)) ->
    incl (domain news) (map snd names) ->
    lookup equiv_dec env x = Some (drec r) ->
    (forall f v, assoc_lookupr string_dec names f = Some v ->
                 exists d, assoc_lookupr ODT_eqdec r f = Some d
                           /\ lookup equiv_dec news v = Some d) ->
    forall l1,
      ~ In x (domain l1) ->
      (forall v, In v (domain l1) -> ~ In v (map snd names)) ->
      @nnrc_eval _ h cenv (l1 ++ news ++ env) e'
      = @nnrc_eval _ h cenv (l1 ++ env) e.
  Proof.
    intros Hx Hdots Hfree Hnews Hrec Hfields.
    assert (Hrem: forall l1 e0,
               (forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e0)) ->
               @nnrc_eval _ h cenv (l1 ++ news ++ env) e0
               = @nnrc_eval _ h cenv (l1 ++ env) e0).
    { intros l1 e0 H; apply let_rec_fields_eval_remove; auto. }
    assert (Hbody: forall (y:var) (d:data) l1 b,
               (forall v, In v (map snd names) -> ~ In v (remove string_eqdec y (nnrc_free_vars b))) ->
               ~ In y (map snd names) ->
               @nnrc_eval _ h cenv ((y,d) :: l1 ++ news ++ env) b
               = @nnrc_eval _ h cenv ((y,d) :: l1 ++ env) b).
    { intros y d l1 b H ny; apply (Hrem ((y,d)::l1)).
      intros v inv inb; apply (H v inv).
      apply remove_in_neq; trivial.
      intros ->; tauto. }
    revert e' Hdots Hfree.
    induction e; intros e' Hdots Hfree l1 Hl1x Hl1; simpl in Hdots, Hfree.
    - inversion Hdots; subst; apply Hrem; trivial.
    - destruct (string_dec v x); [ discriminate | ].
      inversion Hdots; subst; apply Hrem; trivial.
    - inversion Hdots; subst; apply Hrem; trivial.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [ | discriminate ].
      destruct (nnrc_dots_to_vars x names e2) eqn:E2; [ | discriminate ].
      inversion Hdots; subst.
      assert (F1: forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e1))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      assert (F2: forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e2))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      specialize (IHe1 _ eq_refl F1 l1 Hl1x Hl1).
      specialize (IHe2 _ eq_refl F2 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1, IHe2; reflexivity.
    - assert (Hrec': lift (NNRCUnop u) (nnrc_dots_to_vars x names e) = Some e' ->
                     @nnrc_eval _ h cenv (l1 ++ news ++ env) e'
                     = @nnrc_eval _ h cenv (l1 ++ env) (NNRCUnop u e)).
      { destruct (nnrc_dots_to_vars x names e) eqn:E1; simpl; [ | discriminate ].
        intros HH; inversion HH; subst.
        specialize (IHe _ eq_refl Hfree l1 Hl1x Hl1).
        unfold nnrc_eval in *; simpl; rewrite IHe; reflexivity. }
      destruct u; auto.
      destruct e; auto.
      destruct (string_dec v x).
      + subst v.
        destruct (assoc_lookupr string_dec names s) as [w| ] eqn:E; simpl in Hdots; [ | discriminate ].
        inversion Hdots; subst.
        destruct (Hfields _ _ E) as [d [Hr Hw]].
        unfold nnrc_eval; simpl.
        rewrite (let_rec_fields_lookup_app _ l1 env x Hl1x).
        match goal with
        | |- context [lookup ?d env x] =>
          replace (lookup d env x) with (Some (drec r)) by (symmetry; exact Hrec)
        end; simpl.
        rewrite let_rec_fields_lookup_app.
        * unfold edot; rewrite Hr.
          apply let_rec_fields_lookup_app_some; exact Hw.
        * intros inn; apply (Hl1 w inn).
          apply assoc_lookupr_in in E.
          apply (in_map snd) in E; trivial.
      + inversion Hdots; subst; apply Hrem; trivial.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [ | discriminate ].
      assert (F1: forall w, In w (map snd names) -> ~ In w (nnrc_free_vars e1))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      assert (F2: forall w, In w (map snd names) -> ~ In w (remove string_eqdec v (nnrc_free_vars e2)))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      specialize (IHe1 _ eq_refl F1 l1 Hl1x Hl1).
      destruct (string_dec v x).
      + subst v; inversion Hdots; subst.
        unfold nnrc_eval in *; simpl; rewrite IHe1.
        destruct (nnrc_core_eval h cenv (l1 ++ env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
        apply (Hbody x d l1 e2 F2 Hx).
      + destruct (in_dec string_dec v (map snd names)) as [|nv]; [ discriminate | ].
        destruct (nnrc_dots_to_vars x names e2) eqn:E2; [ | discriminate ].
        inversion Hdots; subst.
        unfold nnrc_eval in *; simpl; rewrite IHe1.
        destruct (nnrc_core_eval h cenv (l1 ++ env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
        apply (IHe2 _ eq_refl) with (l1:=(v,d)::l1).
        * intros w inw inn; apply (F2 w inw).
          apply remove_in_neq; trivial.
          intros ->; tauto.
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [ | discriminate ].
      assert (F1: forall w, In w (map snd names) -> ~ In w (nnrc_free_vars e1))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      assert (F2: forall w, In w (map snd names) -> ~ In w (remove string_eqdec v (nnrc_free_vars e2)))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      specialize (IHe1 _ eq_refl F1 l1 Hl1x Hl1).
      destruct (string_dec v x).
      + subst v; inversion Hdots; subst.
        unfold nnrc_eval in *; simpl; rewrite IHe1.
        destruct (nnrc_core_eval h cenv (l1 ++ env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
        destruct d; trivial.
        f_equal; apply lift_map_ext; intros d _.
        apply (Hbody x d l1 e2 F2 Hx).
      + destruct (in_dec string_dec v (map snd names)) as [|nv]; [ discriminate | ].
        destruct (nnrc_dots_to_vars x names e2) eqn:E2; [ | discriminate ].
        inversion Hdots; subst.
        unfold nnrc_eval in *; simpl; rewrite IHe1.
        destruct (nnrc_core_eval h cenv (l1 ++ env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
        destruct d; trivial.
        f_equal; apply lift_map_ext; intros d _.
        apply (IHe2 _ eq_refl) with (l1:=(v,d)::l1).
        * intros w inw inn; apply (F2 w inw).
          apply remove_in_neq; trivial.
          intros ->; tauto.
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [ | discriminate ].
      destruct (nnrc_dots_to_vars x names e2) eqn:E2; [ | discriminate ].
      destruct (nnrc_dots_to_vars x names e3) eqn:E3; [ | discriminate ].
      inversion Hdots; subst.
      assert (F1: forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e1))
        by (intros w inw inn; apply (Hfree w inw); rewrite !in_app_iff; auto).
      assert (F2: forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e2))
        by (intros w inw inn; apply (Hfree w inw); rewrite !in_app_iff; auto).
      assert (F3: forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e3))
        by (intros w inw inn; apply (Hfree w inw); rewrite !in_app_iff; auto).
      specialize (IHe1 _ eq_refl F1 l1 Hl1x Hl1).
      specialize (IHe2 _ eq_refl F2 l1 Hl1x Hl1).
      specialize (IHe3 _ eq_refl F3 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1, IHe2, IHe3; reflexivity.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [ | discriminate ].
      match type of Hdots with
      | match ?a with _ => _ end = _ => destruct a as [el| ] eqn:El; [ | discriminate ]
      end.
      match type of Hdots with
      | match ?a with _ => _ end = _ => destruct a as [er| ] eqn:Er; [ | discriminate ]
      end.
      inversion Hdots; subst.
      assert (F1: forall w, In w (map snd names) -> ~ In w (nnrc_free_vars e1))
        by (intros w inw inn; apply (Hfree w inw); rewrite !in_app_iff; auto).
      assert (F2: forall w, In w (map snd names) -> ~ In w (remove string_eqdec v (nnrc_free_vars e2)))
        by (intros w inw inn; apply (Hfree w inw); rewrite !in_app_iff; auto).
      assert (F3: forall w, In w (map snd names) -> ~ In w (remove string_eqdec v0 (nnrc_free_vars e3)))
        by (intros w inw inn; apply (Hfree w inw); rewrite !in_app_iff; auto).
      specialize (IHe1 _ eq_refl F1 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1.
      destruct (nnrc_core_eval h cenv (l1 ++ env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
      destruct d; trivial.
      + destruct (string_dec v x).
        * subst v; inversion El; subst; apply (Hbody x d l1 el F2 Hx).
        * destruct (in_dec string_dec v (map snd names)) as [|nv]; [ discriminate | ].
          apply (IHe2 _ El) with (l1:=(v,d)::l1).
          -- intros w inw inn; apply (F2 w inw).
             apply remove_in_neq; trivial.
             intros ->; tauto.
          -- simpl; intros [?|?]; [ congruence | tauto ].
          -- simpl; intros w [<-|inw]; auto.
      + destruct (string_dec v0 x).
        * subst v0; inversion Er; subst; apply (Hbody x d l1 er F3 Hx).
        * destruct (in_dec string_dec v0 (map snd names)) as [|nv]; [ discriminate | ].
          apply (IHe3 _ Er) with (l1:=(v0,d)::l1).
          -- intros w inw inn; apply (F3 w inw).
             apply remove_in_neq; trivial.
             intros ->; tauto.
          -- simpl; intros [?|?]; [ congruence | tauto ].
          -- simpl; intros w [<-|inw]; auto.
    - destruct (in_dec string_dec x (nnrc_free_vars e)); [ discriminate | ].
      inversion Hdots; subst; apply Hrem; trivial.
  Qed.

  (** The value of a tree of record constructions: the values of its leaves
      are computed, and each field of the record holds the value of its leaf. *)
  Lemma nnrc_rec_tree_eval h cenv env t fields :
    nnrc_rec_tree_fields t = Some fields ->
    match lift_map (fun fe => @nnrc_eval _ h cenv env (snd fe)) fields with
    | Some ds =>
      exists r, @nnrc_eval _ h cenv env t = Some (drec r)
                /\ forall f, assoc_lookupr ODT_eqdec r f
                             = assoc_lookupr ODT_eqdec (combine (map fst fields) ds) f
    | None => @nnrc_eval _ h cenv env t = None
    end.
  Proof.
    revert fields; induction t; intros fields H; simpl in H; try discriminate.
    - destruct b; try discriminate.
      destruct (nnrc_rec_tree_fields t1) as [l1| ]; [ | discriminate ].
      destruct (nnrc_rec_tree_fields t2) as [l2| ]; [ | discriminate ].
      inversion H; subst; clear H.
      specialize (IHt1 _ eq_refl); specialize (IHt2 _ eq_refl).
      rewrite let_rec_fields_lift_map_app, map_app.
      assert (E: @nnrc_eval _ h cenv env (NNRCBinop OpRecConcat t1 t2)
                 = olift2 (fun d1 d2 => binary_op_eval h OpRecConcat d1 d2)
                          (@nnrc_eval _ h cenv env t1) (@nnrc_eval _ h cenv env t2))
        by reflexivity.
      rewrite E; clear E.
      destruct (lift_map (fun fe => nnrc_eval env (snd fe)) l1) as [ds1| ] eqn:E1.
      + destruct IHt1 as [r1 [Ht1 Hr1]]; rewrite Ht1.
        destruct (lift_map (fun fe => nnrc_eval env (snd fe)) l2) as [ds2| ] eqn:E2.
        * destruct IHt2 as [r2 [Ht2 Hr2]]; rewrite Ht2; cbn [olift2 binary_op_eval].
          eexists; split; [ reflexivity | ].
          intros f.
          unfold rec_concat_sort.
          eapply eq_trans; [ apply assoc_lookupr_drec_sort | ].
          rewrite let_rec_fields_combine_app
            by (rewrite length_map; symmetry; eapply let_rec_fields_lift_map_length; eauto).
          etransitivity; [ apply assoc_lookupr_app | ]; symmetry; etransitivity; [ apply assoc_lookupr_app | ]; rewrite Hr1, Hr2; reflexivity.
        * rewrite IHt2; reflexivity.
      + rewrite IHt1; reflexivity.
    - destruct u; try discriminate.
      inversion H; subst; clear H.
      simpl.
      unfold nnrc_eval; simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t)); simpl; trivial.
      eexists; split; reflexivity.
  Qed.

  (** [let v₁ = e₁ in … in body] evaluates the [eᵢ] then [body], when no [vᵢ]
      is free in an [eⱼ]. *)
  Lemma let_rec_fields_lets_eval h cenv vs es body env :
    length vs = length es ->
    (forall v e, In v vs -> In e es -> ~ In v (nnrc_free_vars e)) ->
    @nnrc_eval _ h cenv env (let_rec_fields_lets (combine vs es) body)
    = match lift_map (@nnrc_eval _ h cenv env) es with
      | Some ds => @nnrc_eval _ h cenv (rev (combine vs ds) ++ env) body
      | None => None
      end.
  Proof.
    revert es env; induction vs as [|v vs IH]; intros [|e es] env L F;
      try discriminate; trivial.
    assert (E: @nnrc_eval _ h cenv env
                          (let_rec_fields_lets (combine (v::vs) (e::es)) body)
               = match @nnrc_eval _ h cenv env e with
                 | Some d => @nnrc_eval _ h cenv ((v,d)::env)
                                        (let_rec_fields_lets (combine vs es) body)
                 | None => None
                 end) by reflexivity.
    rewrite E; clear E; simpl lift_map.
    destruct (@nnrc_eval _ h cenv env e) as [d| ]; trivial.
    rewrite IH.
    - assert (E: lift_map (@nnrc_eval _ h cenv ((v,d)::env)) es
                 = lift_map (@nnrc_eval _ h cenv env) es).
      { apply lift_map_ext; intros e0 inn.
        apply (@nnrc_eval_remove_free_env _ h cenv nil v d env e0).
        apply F; simpl; auto. }
      rewrite E.
      destruct (lift_map (@nnrc_eval _ h cenv env) es); simpl; trivial.
      rewrite <- app_assoc; reflexivity.
    - simpl in L; congruence.
    - intros; apply F; simpl; auto.
  Qed.

  (** [let x = [f₁:v₁] ⊕ … ⊕ [fₙ:vₙ] in e ≡ let x₁ = v₁ in … let xₙ = vₙ in e[x.fᵢ := xᵢ]] *)
  Lemma let_rec_fields_split x t body fields vs body' avoid :
    nnrc_rec_tree_fields t = Some fields ->
    NoDup (map fst fields) ->
    length vs = length fields ->
    NoDup vs ->
    (forall v, In v vs -> ~ In v avoid) ->
    incl (x :: nnrc_free_vars body ++ nnrc_free_vars t) avoid ->
    nnrc_dots_to_vars x (combine (map fst fields) vs) body = Some body' ->
    nnrc_eq (NNRCLet x t body)
            (let_rec_fields_lets (combine vs (map snd fields)) body').
  Proof.
    intros Ht NDf L NDv Fv Hav Hdots h cenv env _ _.
    assert (Lf: length vs = length (map fst fields)) by (rewrite length_map; trivial).
    assert (Hsnd: map snd (combine (map fst fields) vs) = vs)
      by (apply let_rec_fields_codomain_combine; trivial).
    assert (Hx: ~ In x vs).
    { intros inn; apply (Fv x inn); apply Hav; simpl; auto. }
    rewrite let_rec_fields_lets_eval.
    2: { rewrite length_map; trivial. }
    2: { intros v e inv ine inf; apply (Fv v inv); apply Hav.
         simpl; right; apply in_app_iff; right.
         apply (nnrc_rec_tree_free_vars t fields Ht v e); trivial. }
    assert (E: @nnrc_eval _ h cenv env (NNRCLet x t body)
               = match @nnrc_eval _ h cenv env t with
                 | Some d => @nnrc_eval _ h cenv ((x,d)::env) body
                 | None => None
                 end) by reflexivity.
    rewrite E; clear E.
    rewrite let_rec_fields_lift_map_map.
    pose proof (nnrc_rec_tree_eval h cenv env t fields Ht) as Htree.
    destruct (lift_map (fun fe => nnrc_eval env (snd fe)) fields) as [ds| ] eqn:Eds;
      [ | rewrite Htree; reflexivity ].
    destruct Htree as [r [Et Hr]]; rewrite Et.
    assert (Ld: length ds = length (map fst fields)).
    { rewrite length_map; eapply let_rec_fields_lift_map_length; eauto. }
    set (news := rev (combine vs ds)).
    assert (Hnews: forall v, In v (domain news) -> In v vs)
      by (intros v; apply let_rec_fields_news_domain).
    transitivity (@nnrc_eval _ h cenv (news ++ (x, drec r) :: env) body').
    - symmetry.
      apply (nnrc_dots_to_vars_eval h cenv x (combine (map fst fields) vs)
                                    body body' news ((x,drec r)::env) r)
        with (l1:=nil); trivial.
      + rewrite Hsnd; trivial.
      + intros v; rewrite Hsnd; intros inv inb; apply (Fv v inv); apply Hav.
        simpl; right; apply in_app_iff; auto.
      + intros v; rewrite Hsnd; auto.
      + simpl; destruct (equiv_dec x x); [ reflexivity | congruence ].
      + intros f v Hf.
        destruct (let_rec_fields_env_lookup (map fst fields) vs ds f v ODT_eqdec)
          as [d [H1 H2]]; trivial.
        exists d; split; trivial.
        etransitivity; [ apply Hr | exact H1 ].
      + simpl; tauto.
      + simpl; tauto.
    - apply (@nnrc_eval_remove_free_env _ h cenv news x (drec r) env body').
      apply (nnrc_dots_to_vars_not_free x (combine (map fst fields) vs) body); trivial.
      rewrite Hsnd; trivial.
  Qed.

  (** An either on a tree of [if], [either] and [let] whose leaves are left
      or right values.

      [either_tree_push t yl e1 yr e2] is [either t (yl -> e1) (yr -> e2)]
      pushed to the leaves of [t], where the branch is known.  Any other
      subterm keeps its either. *)
  Fixpoint either_tree_push (t:nnrc) (yl:var) (e1:nnrc) (yr:var) (e2:nnrc) : nnrc :=
    match t with
    | NNRCUnop OpLeft p => NNRCLet yl p e1
    | NNRCUnop OpRight p => NNRCLet yr p e2
    | NNRCConst (dleft d) => NNRCLet yl (NNRCConst d) e1
    | NNRCConst (dright d) => NNRCLet yr (NNRCConst d) e2
    | NNRCIf c a b =>
      NNRCIf c (either_tree_push a yl e1 yr e2) (either_tree_push b yl e1 yr e2)
    | NNRCEither s x a y b =>
      NNRCEither s x (either_tree_push a yl e1 yr e2) y (either_tree_push b yl e1 yr e2)
    | NNRCLet x e a => NNRCLet x e (either_tree_push a yl e1 yr e2)
    | _ => NNRCEither t yl e1 yr e2
    end.

  (** The number of left and of right leaves of the tree, when all its leaves
      are left or right values. *)
  Fixpoint either_tree_leaves (t:nnrc) : option (nat * nat) :=
    match t with
    | NNRCUnop OpLeft _ => Some (1, 0)
    | NNRCUnop OpRight _ => Some (0, 1)
    | NNRCConst (dleft _) => Some (1, 0)
    | NNRCConst (dright _) => Some (0, 1)
    | NNRCIf _ a b
    | NNRCEither _ _ a _ b =>
      match either_tree_leaves a, either_tree_leaves b with
      | Some (al, ar), Some (bl, br) => Some (al + bl, ar + br)
      | _, _ => None
      end
    | NNRCLet _ _ a => either_tree_leaves a
    | _ => None
    end.

  (** The variables bound at the tree positions of [t]. *)
  Fixpoint either_tree_binders (t:nnrc) : list var :=
    match t with
    | NNRCIf _ a b => either_tree_binders a ++ either_tree_binders b
    | NNRCEither _ x a y b => x :: y :: either_tree_binders a ++ either_tree_binders b
    | NNRCLet x _ a => x :: either_tree_binders a
    | _ => nil
    end.

  (** Whether one of the binders [bs] would capture a free variable of the
      branch [e], which binds [y]. *)
  Definition either_tree_captures (bs:list var) (y:var) (e:nnrc) : bool :=
    existsb (fun x => if in_dec string_dec x (remove string_dec y (nnrc_free_vars e))
                      then true else false) bs.

  Definition either_tree_is_node (t:nnrc) : bool :=
    match t with
    | NNRCIf _ _ _ | NNRCEither _ _ _ _ _ | NNRCLet _ _ _ => true
    | _ => false
    end.

  (** A branch that may be copied. *)
  Definition either_tree_copiable (e:nnrc) : bool :=
    match e with
    | NNRCVar _ | NNRCConst _ => true
    | _ => false
    end.

  (** When the either on [t] is pushed to the leaves of [t]. *)
  Definition either_tree_guard (t:nnrc) (yl:var) (e1:nnrc) (yr:var) (e2:nnrc) : bool :=
    either_tree_is_node t &&
    match either_tree_leaves t with
    | Some (nl, nr) =>
      (Nat.leb nl 1 || either_tree_copiable e1) &&
      (Nat.leb nr 1 || either_tree_copiable e2) &&
      negb (either_tree_captures (either_tree_binders t) yl e1) &&
      negb (either_tree_captures (either_tree_binders t) yr e2)
    | None => false
    end.

  (** Under the binder [y] of a branch, a variable that is not free in the
      branch, or is [y] itself, can be dropped from the environment. *)
  Lemma either_tree_drop_eval {h:brand_relation_t} cenv y v x d env e :
    (In x (nnrc_free_vars e) -> x = y) ->
    @nnrc_eval _ h cenv ((y,v)::(x,d)::env) e = @nnrc_eval _ h cenv ((y,v)::env) e.
  Proof.
    intros Hx.
    destruct (string_dec x y) as [->|neq].
    - unfold nnrc_eval.
      apply nnrc_core_eval_lookup_equiv_on.
      red; intros z _; simpl.
      repeat match_destr.
    - apply (@nnrc_eval_remove_free_env _ h cenv ((y,v)::nil) x d env e).
      intros HI; apply neq; auto.
  Qed.

  (** [either_tree_push] does not change the value, when no binder of the tree
      captures a free variable of the branches. *)
  Lemma either_tree_push_eval {h:brand_relation_t} cenv t yl e1 yr e2 :
    (forall x, In x (either_tree_binders t) ->
               (In x (nnrc_free_vars e1) -> x = yl) /\ (In x (nnrc_free_vars e2) -> x = yr)) ->
    forall env,
      @nnrc_eval _ h cenv env (either_tree_push t yl e1 yr e2)
      = @nnrc_eval _ h cenv env (NNRCEither t yl e1 yr e2).
  Proof.
    induction t; intros Hb env; try reflexivity.
    - (* constant *)
      destruct d; reflexivity.
    - (* left, right *)
      destruct u; try reflexivity;
        unfold nnrc_eval; simpl;
        destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t)); reflexivity.
    - (* let *)
      simpl in Hb.
      unfold nnrc_eval in *; simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t1)) as [d| ]; trivial.
      rewrite IHt2 by (intros; apply Hb; right; trivial).
      simpl.
      destruct (nnrc_core_eval h cenv ((v,d)::env) (nnrc_to_nnrc_base t2)) as [d'| ]; trivial.
      destruct (Hb v (or_introl eq_refl)) as [H1 H2].
      destruct d'; trivial.
      + apply (@either_tree_drop_eval h cenv yl d' v d env e1 H1).
      + apply (@either_tree_drop_eval h cenv yr d' v d env e2 H2).
    - (* if *)
      simpl in Hb.
      unfold nnrc_eval in *; simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t1)) as [d| ]; trivial.
      destruct d; trivial.
      destruct b.
      + apply IHt2; intros; apply Hb; apply in_or_app; left; trivial.
      + apply IHt3; intros; apply Hb; apply in_or_app; right; trivial.
    - (* either *)
      simpl in Hb.
      unfold nnrc_eval in *; simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t1)) as [d| ]; trivial.
      destruct d as [| | | | | | | d| d| | ]; trivial.
      + rewrite IHt2 by (intros; apply Hb; right; right; apply in_or_app; left; trivial).
        simpl.
        destruct (nnrc_core_eval h cenv ((v,d)::env) (nnrc_to_nnrc_base t2)) as [d'| ]; trivial.
        destruct (Hb v (or_introl eq_refl)) as [H1 H2].
        destruct d'; trivial.
        * apply (@either_tree_drop_eval h cenv yl d' v d env e1 H1).
        * apply (@either_tree_drop_eval h cenv yr d' v d env e2 H2).
      + rewrite IHt3 by (intros; apply Hb; right; right; apply in_or_app; right; trivial).
        simpl.
        destruct (nnrc_core_eval h cenv ((v0,d)::env) (nnrc_to_nnrc_base t3)) as [d'| ]; trivial.
        destruct (Hb v0 (or_intror (or_introl eq_refl))) as [H1 H2].
        destruct d'; trivial.
        * apply (@either_tree_drop_eval h cenv yl d' v0 d env e1 H1).
        * apply (@either_tree_drop_eval h cenv yr d' v0 d env e2 H2).
  Qed.

  Lemma either_tree_captures_false bs y e :
    either_tree_captures bs y e = false ->
    forall x, In x bs -> In x (nnrc_free_vars e) -> x = y.
  Proof.
    intros Hc x Hx Hfv.
    destruct (string_dec x y) as [->|neq]; trivial.
    assert (E: either_tree_captures bs y e = true).
    { apply existsb_exists; exists x; split; trivial.
      destruct (in_dec string_dec x (remove string_dec y (nnrc_free_vars e))) as [|nin]; trivial.
      elim nin; apply in_in_remove; trivial. }
    congruence.
  Qed.

  (** [either t (yl -> e1) (yr -> e2) ≡ either_tree_push t yl e1 yr e2] *)
  Lemma nnrc_either_tree_push_eq t yl e1 yr e2 :
    either_tree_captures (either_tree_binders t) yl e1 = false ->
    either_tree_captures (either_tree_binders t) yr e2 = false ->
    nnrc_eq (NNRCEither t yl e1 yr e2) (either_tree_push t yl e1 yr e2).
  Proof.
    intros H1 H2 h cenv env _ _.
    symmetry; apply either_tree_push_eval.
    intros x Hx; split; intros Hfv.
    - apply (either_tree_captures_false _ _ _ H1); trivial.
    - apply (either_tree_captures_false _ _ _ H2); trivial.
  Qed.

  (** When the guard holds, no binder of the tree captures a variable of a
      branch. *)
  Lemma either_tree_guard_captures t yl e1 yr e2 :
    either_tree_guard t yl e1 yr e2 = true ->
    either_tree_captures (either_tree_binders t) yl e1 = false /\
    either_tree_captures (either_tree_binders t) yr e2 = false.
  Proof.
    unfold either_tree_guard.
    destruct (either_tree_leaves t) as [[nl nr] | ];
      [ | rewrite andb_false_r; discriminate].
    rewrite !andb_true_iff, !negb_true_iff.
    tauto.
  Qed.

  (** Pushing a loop into the tree of the body of an inner loop.

      [nnrc_for_tree_push b x e3] is [b], a tree of [if], [either] and [let]
      expressions that compute a collection, in which each leaf [u] is
      replaced by [for x in u do e3]. A singleton leaf [{e}] gives
      [{ let x = e in e3 }], the empty bag stays the empty bag, and the
      loop enters a leaf that is itself a flattened loop. *)
  Fixpoint nnrc_for_tree_push (b:nnrc) (x:var) (e3:nnrc) : nnrc :=
    match b with
    | NNRCUnop OpBag e => NNRCUnop OpBag (NNRCLet x e e3)
    | NNRCConst (dcoll nil) => NNRCConst (dcoll nil)
    | NNRCIf c a1 a2 =>
      NNRCIf c (nnrc_for_tree_push a1 x e3) (nnrc_for_tree_push a2 x e3)
    | NNRCEither s y a1 z a2 =>
      NNRCEither s y (nnrc_for_tree_push a1 x e3) z (nnrc_for_tree_push a2 x e3)
    | NNRCLet y e a => NNRCLet y e (nnrc_for_tree_push a x e3)
    | NNRCUnop OpFlatten (NNRCFor y e1 b') =>
      NNRCUnop OpFlatten (NNRCFor y e1 (nnrc_for_tree_push b' x e3))
    | u => NNRCFor x u e3
    end.

  (** All the leaves of the tree are singletons or the empty bag. *)
  Fixpoint nnrc_for_tree_bags (b:nnrc) : bool :=
    match b with
    | NNRCUnop OpBag _ => true
    | NNRCConst (dcoll nil) => true
    | NNRCIf _ a1 a2
    | NNRCEither _ _ a1 _ a2 => nnrc_for_tree_bags a1 && nnrc_for_tree_bags a2
    | NNRCLet _ _ a => nnrc_for_tree_bags a
    | NNRCUnop OpFlatten (NNRCFor _ _ b') => nnrc_for_tree_bags b'
    | _ => false
    end.

  (** The number of singleton leaves of the tree, that is, the number of
      copies of [e3] that [nnrc_for_tree_push] makes on such a tree. *)
  Fixpoint nnrc_for_tree_leaves (b:nnrc) : nat :=
    match b with
    | NNRCUnop OpBag _ => 1
    | NNRCIf _ a1 a2
    | NNRCEither _ _ a1 _ a2 => nnrc_for_tree_leaves a1 + nnrc_for_tree_leaves a2
    | NNRCLet _ _ a => nnrc_for_tree_leaves a
    | NNRCUnop OpFlatten (NNRCFor _ _ b') => nnrc_for_tree_leaves b'
    | _ => 0
    end.

  (** The variables bound above the leaves of the tree. *)
  Fixpoint nnrc_for_tree_binders (b:nnrc) : list var :=
    match b with
    | NNRCIf _ a1 a2 => nnrc_for_tree_binders a1 ++ nnrc_for_tree_binders a2
    | NNRCEither _ y a1 z a2 =>
      y :: z :: nnrc_for_tree_binders a1 ++ nnrc_for_tree_binders a2
    | NNRCLet y _ a => y :: nnrc_for_tree_binders a
    | NNRCUnop OpFlatten (NNRCFor y _ b') => y :: nnrc_for_tree_binders b'
    | _ => nil
    end.

  (** Expressions that are cheap to copy. *)
  Definition nnrc_for_tree_small (e:nnrc) : bool :=
    match e with
    | NNRCVar _
    | NNRCConst _
    | NNRCUnop _ (NNRCVar _)
    | NNRCUnop _ (NNRCConst _) => true
    | _ => false
    end.

  (** The check of the variables made by the optimizer. *)
  Lemma nnrc_for_tree_binders_fresh (vars fv:list var) :
    existsb (fun v => if in_dec string_dec v fv then true else false) vars = false ->
    forall v, In v vars -> ~ In v fv.
  Proof.
    intros Hex v Hv isin.
    assert (E: existsb (fun v => if in_dec string_dec v fv then true else false) vars = true).
    { apply existsb_exists; exists v; split; trivial.
      destruct (in_dec string_dec v fv); tauto. }
    congruence.
  Qed.

  (** Mapping [F] over the flattening of the results of [g] is flattening the
      mapping of [F] over each result of [g]. Both fail together. *)
  Lemma nnrc_for_tree_flatten_map (g F:data -> option data) (l:list data) :
    match lift_map g l with
    | Some r => match oflatten r with Some m => lift dcoll (lift_map F m) | None => None end
    | None => None
    end =
    match lift_map (fun d => match g d with
                             | Some (dcoll m) => lift dcoll (lift_map F m)
                             | _ => None
                             end) l with
    | Some r => lift dcoll (oflatten r)
    | None => None
    end.
  Proof.
    assert (Happ: forall m1 m2 : list data,
               lift_map F (m1 ++ m2) =
               match lift_map F m1 with
               | Some r1 => lift (fun r2 => r1 ++ r2) (lift_map F m2)
               | None => None
               end).
    { intros m1 m2; induction m1 as [| d m1 IH]; simpl.
      - destruct (lift_map F m2); reflexivity.
      - destruct (F d); trivial.
        rewrite IH.
        destruct (lift_map F m1); simpl; trivial.
        destruct (lift_map F m2); reflexivity. }
    assert (Hcons: forall d r,
               oflatten (d :: r) =
               match d with
               | dcoll m => lift (fun m' => m ++ m') (oflatten r)
               | _ => None
               end).
    { intros d r; destruct d; reflexivity. }
    induction l as [| a l IH]; simpl; trivial.
    destruct (g a) as [d| ]; trivial.
    destruct (lift_map g l) as [r| ]; simpl lift; cbv iota beta.
    - rewrite Hcons.
      destruct d as [| | | | |m| | | | | ]; trivial.
      destruct (oflatten r) as [m'| ]; simpl.
      + rewrite Happ.
        destruct (lift_map F m) as [fm| ]; simpl; trivial.
        destruct (lift_map _ l) as [rs| ]; simpl in *.
        * rewrite Hcons.
          destruct (lift_map F m') as [fm'| ]; destruct (oflatten rs);
            simpl in *; congruence.
        * destruct (lift_map F m') as [fm'| ]; simpl in *; congruence.
      + destruct (lift_map F m) as [fm| ]; simpl; trivial.
        destruct (lift_map _ l) as [rs| ]; simpl in *; trivial.
        rewrite Hcons.
        destruct (oflatten rs); simpl in *; congruence.
    - destruct d as [| | | | |m| | | | | ]; trivial.
      destruct (lift_map F m) as [fm| ]; simpl; trivial.
      destruct (lift_map _ l) as [rs| ]; simpl in *; trivial.
      rewrite Hcons.
      destruct (oflatten rs); simpl in *; congruence.
  Qed.

  (** If [q] maps [e3] over the collection [b] returns, in every environment
      extended with [y], then [flatten (for y in e1 do q)] maps [e3] over the
      collection [flatten (for y in e1 do b)] returns, when [y] is not free in
      [e3] (other than [x]). *)
  Lemma nnrc_for_tree_flatten_eval h cenv env x y e1 q b e3 :
    ~ In y (remove string_dec x (nnrc_free_vars e3)) ->
    (forall d,
        @nnrc_eval _ h cenv ((y,d)::env) q =
        match @nnrc_eval _ h cenv ((y,d)::env) b with
        | Some (dcoll l) =>
          lift dcoll (lift_map (fun d' => @nnrc_eval _ h cenv ((x,d')::(y,d)::env) e3) l)
        | _ => None
        end) ->
    @nnrc_eval _ h cenv env (NNRCUnop OpFlatten (NNRCFor y e1 q)) =
    match @nnrc_eval _ h cenv env (NNRCUnop OpFlatten (NNRCFor y e1 b)) with
    | Some (dcoll l) =>
      lift dcoll (lift_map (fun d => @nnrc_eval _ h cenv ((x,d)::env) e3) l)
    | _ => None
    end.
  Proof.
    intros nin Hq.
    assert (Hbody: forall d,
               @nnrc_eval _ h cenv ((y,d)::env) q =
               match @nnrc_eval _ h cenv ((y,d)::env) b with
               | Some (dcoll l) =>
                 lift dcoll (lift_map (fun d => @nnrc_eval _ h cenv ((x,d)::env) e3) l)
               | _ => None
               end).
    { intros d.
      rewrite Hq.
      destruct (@nnrc_eval _ h cenv ((y,d)::env) b) as [d0| ]; trivial.
      destruct d0; trivial.
      f_equal; apply lift_map_ext; intros d' _.
      unfold nnrc_eval.
      apply nnrc_core_eval_lookup_equiv_on.
      rewrite <- nnrc_to_nnrc_base_free_vars_same.
      intros z inz; simpl.
      destruct (string_eqdec z x); trivial.
      destruct (string_eqdec z y); trivial.
      elim nin.
      apply in_in_remove; unfold equiv, complement in *; subst; auto. }
    clear Hq.
    unfold nnrc_eval in *; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [d1| ]; trivial.
    destruct d1 as [| | | | |l| | | | | ]; trivial.
    simpl.
    unfold var in *.
    rewrite (lift_map_ext _ _ l (fun d _ => Hbody d)).
    pose proof (nnrc_for_tree_flatten_map
                  (fun d => nnrc_core_eval h cenv ((y,d)::env) (nnrc_to_nnrc_base b))
                  (fun d => nnrc_core_eval h cenv ((x,d)::env) (nnrc_to_nnrc_base e3))
                  l) as Hmap.
    simpl.
    destruct (lift_map (fun d => nnrc_core_eval h cenv ((y,d)::env) (nnrc_to_nnrc_base b)) l)
      as [r| ]; simpl.
    - destruct (oflatten r) as [m| ]; simpl;
        destruct (lift_map _ l) as [rs| ]; simpl in *; congruence.
    - destruct (lift_map _ l) as [rs| ]; simpl in *; congruence.
  Qed.

  (** [push b x e3] evaluates [b] and maps [e3] over the collection it
      returns, when no variable bound above the leaves of [b] is free in [e3]
      (other than [x]). *)
  Lemma nnrc_for_tree_push_eval h cenv env b x e3 :
    (forall v, In v (nnrc_for_tree_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    @nnrc_eval _ h cenv env (nnrc_for_tree_push b x e3) =
    match @nnrc_eval _ h cenv env b with
    | Some (dcoll l) =>
      lift dcoll (lift_map (fun d => @nnrc_eval _ h cenv ((x,d)::env) e3) l)
    | _ => None
    end.
  Proof.
    intros Hfresh.
    assert (Hdrop: forall y d' d env,
               ~ In y (remove string_dec x (nnrc_free_vars e3)) ->
               @nnrc_eval _ h cenv ((x,d)::(y,d')::env) e3 =
               @nnrc_eval _ h cenv ((x,d)::env) e3).
    { intros y d' d env0 nin.
      unfold nnrc_eval.
      apply nnrc_core_eval_lookup_equiv_on.
      rewrite <- nnrc_to_nnrc_base_free_vars_same.
      intros z inz; simpl.
      destruct (string_eqdec z x); trivial.
      destruct (string_eqdec z y); trivial.
      elim nin.
      apply in_in_remove; unfold equiv, complement in *; subst; auto. }
    pose (P := fun b : nnrc =>
                 forall env,
                   (forall v, In v (nnrc_for_tree_binders b) ->
                              ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
                   @nnrc_eval _ h cenv env (nnrc_for_tree_push b x e3) =
                   match @nnrc_eval _ h cenv env b with
                   | Some (dcoll l) =>
                     lift dcoll (lift_map (fun d => @nnrc_eval _ h cenv ((x,d)::env) e3) l)
                   | _ => None
                   end).
    (* the property of [b], and of its body when [b] is a loop *)
    assert (H: P b /\ match b with NNRCFor _ _ b' => P b' | _ => True end);
      [ | exact (proj1 H env Hfresh) ].
    clear env Hfresh.
    induction b; (split; [ | try exact I ]);
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      try assumption; unfold P; intros env Hfresh; try reflexivity.
    - (* const *)
      destruct d; try reflexivity.
      destruct l; reflexivity.
    - (* unop *)
      destruct u; try reflexivity.
      + (* bag *)
        unfold nnrc_eval; simpl.
        destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base b)) as [d| ]; trivial.
        simpl.
        destruct (nnrc_core_eval h cenv ((x, d) :: env) (nnrc_to_nnrc_base e3)) eqn:E3;
          simpl; unfold var in *; unfold olift; rewrite E3; reflexivity.
      + (* flattened loop *)
        destruct b; try reflexivity.
        apply nnrc_for_tree_flatten_eval.
        * apply Hfresh; left; trivial.
        * intros d; apply H0.
          intros; apply Hfresh; right; trivial.
    - (* let *)
      unfold P, nnrc_eval in *; simpl in *.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base b1)) as [d| ]; trivial.
      rewrite H by (intros; apply Hfresh; auto).
      destruct (nnrc_core_eval h cenv ((v, d) :: env) (nnrc_to_nnrc_base b2)) as [d0| ]; trivial.
      destruct d0; trivial.
      f_equal; apply lift_map_ext; intros.
      apply Hdrop; apply Hfresh; auto.
    - (* if *)
      unfold P, nnrc_eval in *; simpl in *.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base b1)) as [d| ]; trivial.
      destruct d; trivial.
      destruct b.
      + apply H1; intros; apply Hfresh; apply in_or_app; auto.
      + apply H; intros; apply Hfresh; apply in_or_app; auto.
    - (* either *)
      unfold P, nnrc_eval in *; simpl in *.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base b1)) as [d| ]; trivial.
      destruct d as [| | | | | | | d| d| | ]; trivial.
      + rewrite H1 by (intros; apply Hfresh; right; right; apply in_or_app; auto).
        destruct (nnrc_core_eval h cenv ((v, d) :: env) (nnrc_to_nnrc_base b2)) as [d0| ]; trivial.
        destruct d0; trivial.
        f_equal; apply lift_map_ext; intros.
        apply Hdrop; apply Hfresh; auto.
      + rewrite H by (intros; apply Hfresh; right; right; apply in_or_app; auto).
        destruct (nnrc_core_eval h cenv ((v0, d) :: env) (nnrc_to_nnrc_base b3)) as [d0| ]; trivial.
        destruct d0; trivial.
        f_equal; apply lift_map_ext; intros.
        apply Hdrop; apply Hfresh; right; auto.
  Qed.

  (** [for x in flatten (for y in e1 do b) do e3 ≡
       flatten (for y in e1 do push b x e3)], for every [b], when neither [y]
      nor a variable bound above the leaves of [b] is free in [e3] (other than
      [x]). *)
  Lemma nnrc_for_tree_push_eq x y e1 b e3 :
    (forall v, In v (y :: nnrc_for_tree_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    nnrc_eq (NNRCFor x (NNRCUnop OpFlatten (NNRCFor y e1 b)) e3)
            (NNRCUnop OpFlatten (NNRCFor y e1 (nnrc_for_tree_push b x e3))).
  Proof.
    intros Hfresh h cenv env _ _.
    change (NNRCUnop OpFlatten (NNRCFor y e1 (nnrc_for_tree_push b x e3)))
      with (nnrc_for_tree_push (NNRCUnop OpFlatten (NNRCFor y e1 b)) x e3).
    rewrite nnrc_for_tree_push_eval by exact Hfresh.
    reflexivity.
  Qed.

  (** Pushing a flattened loop into the tree of a collection.

      A collection computed by a tree of [if], [either] and [let] is iterated
      at each of its leaves. [flatten_for_push b x e3] is [b] in which each
      leaf [u] is replaced by [flatten { e3 | x in u }], an empty bag leaf
      being kept as it is. *)
  Fixpoint flatten_for_push (b:nnrc) (x:var) (e3:nnrc) : nnrc :=
    match b with
    | NNRCConst (dcoll nil) => NNRCConst (dcoll nil)
    | NNRCIf c a1 a2 => NNRCIf c (flatten_for_push a1 x e3) (flatten_for_push a2 x e3)
    | NNRCEither s y a1 z a2 =>
      NNRCEither s y (flatten_for_push a1 x e3) z (flatten_for_push a2 x e3)
    | NNRCLet y e a => NNRCLet y e (flatten_for_push a x e3)
    | u => NNRCUnop OpFlatten (NNRCFor x u e3)
    end.

  (** The number of copies of [e3] that [flatten_for_push] makes. *)
  Fixpoint flatten_for_leaves (b:nnrc) : nat :=
    match b with
    | NNRCConst (dcoll nil) => 0
    | NNRCIf _ a1 a2
    | NNRCEither _ _ a1 _ a2 => flatten_for_leaves a1 + flatten_for_leaves a2
    | NNRCLet _ _ a => flatten_for_leaves a
    | _ => 1
    end.

  (** The variables bound above the leaves of the tree. *)
  Fixpoint flatten_for_binders (b:nnrc) : list var :=
    match b with
    | NNRCIf _ a1 a2 => flatten_for_binders a1 ++ flatten_for_binders a2
    | NNRCEither _ y a1 z a2 =>
      y :: z :: flatten_for_binders a1 ++ flatten_for_binders a2
    | NNRCLet y _ a => y :: flatten_for_binders a
    | _ => nil
    end.

  (** Expressions that are cheap to copy. *)
  Definition flatten_for_small (e:nnrc) : bool :=
    match e with
    | NNRCVar _
    | NNRCConst _
    | NNRCUnop _ (NNRCVar _)
    | NNRCUnop _ (NNRCConst _) => true
    | _ => false
    end.

  (** A variable that is not free in [e] other than as [x] does not change the
      value of [e] below the binding of [x]. *)
  Lemma flatten_for_eval_under h cenv env (x v:var) (z d:data) (e:nnrc) :
    ~ In v (remove string_dec x (nnrc_free_vars e)) ->
    @nnrc_core_eval _ h cenv ((x,z)::(v,d)::env) (nnrc_to_nnrc_base e)
    = @nnrc_core_eval _ h cenv ((x,z)::env) (nnrc_to_nnrc_base e).
  Proof.
    intros nin.
    apply nnrc_core_eval_lookup_equiv_on.
    rewrite <- nnrc_to_nnrc_base_free_vars_same.
    red; simpl; intros w isin.
    destruct (string_eqdec w x); trivial.
    destruct (string_eqdec w v); trivial.
    unfold Equivalence.equiv in *; subst.
    elim nin.
    apply remove_in_neq; auto.
  Qed.

  Lemma flatten_for_lift_flat_map_app {A B} (f:A -> option (list B)) l1 l2 :
    lift_flat_map f (l1 ++ l2)
    = olift (fun r1 => lift (fun r2 => r1 ++ r2) (lift_flat_map f l2))
            (lift_flat_map f l1).
  Proof.
    induction l1; simpl.
    - destruct (lift_flat_map f l2); reflexivity.
    - destruct (f a); trivial.
      rewrite IHl1.
      destruct (lift_flat_map f l1); simpl; trivial.
      destruct (lift_flat_map f l2); simpl; trivial.
      rewrite app_assoc; reflexivity.
  Qed.

  Lemma flatten_for_lift_flat_map_assoc {A B C}
        (f:B -> option (list C)) (g:A -> option (list B)) l :
    olift (lift_flat_map f) (lift_flat_map g l)
    = lift_flat_map (fun a => olift (lift_flat_map f) (g a)) l.
  Proof.
    induction l; simpl; trivial.
    destruct (g a) as [r| ]; simpl; trivial.
    rewrite <- IHl.
    destruct (lift_flat_map g l) as [rl| ]; simpl.
    - apply flatten_for_lift_flat_map_app.
    - destruct (lift_flat_map f r); reflexivity.
  Qed.

  Lemma flatten_for_oflatten_lift_map (f:data -> option data) l :
    olift oflatten (lift_map f l)
    = lift_flat_map (fun d => match f d with
                              | Some (dcoll r) => Some r
                              | _ => None
                              end) l.
  Proof.
    induction l; simpl; trivial.
    destruct (f a) as [d| ]; trivial.
    rewrite <- IHl.
    destruct (lift_map f l) as [rl| ]; simpl.
    - destruct d; reflexivity.
    - destruct d; reflexivity.
  Qed.

  (** The value of [flatten { e3 | x in v }], given the value [v] of the
      collection. *)
  Definition flatten_for_iter h cenv env (x:var) (e3:nnrc) (v:option data) : option data :=
    match v with
    | Some (dcoll l) =>
      lift dcoll
           (lift_flat_map
              (fun z => match @nnrc_core_eval _ h cenv ((x,z)::env) (nnrc_to_nnrc_base e3) with
                        | Some (dcoll r) => Some r
                        | _ => None
                        end) l)
    | _ => None
    end.

  Lemma flatten_for_leaf_eval h cenv env (x:var) (u e3:nnrc) :
    @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base (NNRCUnop OpFlatten (NNRCFor x u e3)))
    = flatten_for_iter h cenv env x e3
                       (@nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base u)).
  Proof.
    simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base u)) as [d| ]; trivial.
    destruct d; trivial; simpl.
    rewrite <- flatten_for_oflatten_lift_map.
    destruct (lift_map
                (fun d1 : data => nnrc_core_eval h cenv ((x, d1) :: env) (nnrc_to_nnrc_base e3)) l);
      reflexivity.
  Qed.

  (** Evaluating [flatten_for_push b x e3] evaluates [b], then iterates [e3]
      over the result. *)
  Lemma flatten_for_push_eval h cenv b x e3 :
    (forall v, In v (flatten_for_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    forall env,
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base (flatten_for_push b x e3))
      = flatten_for_iter h cenv env x e3
                         (@nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base b)).
  Proof.
    induction b; intros Hfresh env;
      try exact (flatten_for_leaf_eval h cenv env x _ e3).
    - (* constant: the empty bag, or a leaf *)
      destruct d; try exact (flatten_for_leaf_eval h cenv env x _ e3).
      destruct l; try exact (flatten_for_leaf_eval h cenv env x _ e3).
      reflexivity.
    - (* let *)
      simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base b1)) as [d| ]; trivial.
      rewrite IHb2 by (intros; apply Hfresh; simpl; auto).
      unfold flatten_for_iter.
      destruct (nnrc_core_eval h cenv ((v, d) :: env) (nnrc_to_nnrc_base b2)) as [r| ]; trivial.
      destruct r; trivial.
      f_equal.
      apply lift_flat_map_ext; intros z _.
      rewrite (flatten_for_eval_under h cenv env x v z d e3)
        by (apply Hfresh; simpl; auto).
      reflexivity.
    - (* if *)
      simpl.
      rewrite IHb2 by (intros; apply Hfresh; simpl; apply in_or_app; auto).
      rewrite IHb3 by (intros; apply Hfresh; simpl; apply in_or_app; auto).
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base b1)) as [d| ]; trivial.
      destruct d; trivial.
      destruct b; reflexivity.
    - (* either *)
      simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base b1)) as [d| ]; trivial.
      destruct d as [| | | | | | | d| d| | ]; trivial.
      + rewrite IHb2
          by (intros; apply Hfresh; simpl; right; right; apply in_or_app; auto).
        unfold flatten_for_iter.
        destruct (nnrc_core_eval h cenv ((v, d) :: env) (nnrc_to_nnrc_base b2)) as [r| ]; trivial.
        destruct r; trivial.
        f_equal.
        apply lift_flat_map_ext; intros z _.
        rewrite (flatten_for_eval_under h cenv env x v z d e3)
          by (apply Hfresh; simpl; auto).
        reflexivity.
      + rewrite IHb3
          by (intros; apply Hfresh; simpl; right; right; apply in_or_app; auto).
        unfold flatten_for_iter.
        destruct (nnrc_core_eval h cenv ((v0, d) :: env) (nnrc_to_nnrc_base b3)) as [r| ]; trivial.
        destruct r; trivial.
        f_equal.
        apply lift_flat_map_ext; intros z _.
        rewrite (flatten_for_eval_under h cenv env x v0 z d e3)
          by (apply Hfresh; simpl; auto).
        reflexivity.
  Qed.

  Lemma flatten_for_binders_fresh y x b e3 :
    existsb (fun v => if in_dec string_dec v (remove string_dec x (nnrc_free_vars e3))
                      then true else false)
            (y :: flatten_for_binders b) = false ->
    forall v, In v (y :: flatten_for_binders b) ->
              ~ In v (remove string_dec x (nnrc_free_vars e3)).
  Proof.
    intros Hex v Hv isin.
    assert (E: existsb (fun v => if in_dec string_dec v (remove string_dec x (nnrc_free_vars e3))
                                 then true else false)
                       (y :: flatten_for_binders b) = true).
    { apply existsb_exists; exists v; split; trivial.
      destruct (in_dec string_dec v (remove string_dec x (nnrc_free_vars e3))); tauto. }
    congruence.
  Qed.

  (** [flatten { e3 | x in flatten { b | y in e1 } }
       ≡ flatten { push b x e3 | y in e1 }], when neither [y] nor a variable
      bound above the leaves of [b] is free in [e3] other than as [x]. *)
  Lemma nnrc_flatten_for_flatten x y e1 b e3 :
    (forall v, In v (y :: flatten_for_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    nnrc_eq
      (NNRCUnop OpFlatten (NNRCFor x (NNRCUnop OpFlatten (NNRCFor y e1 b)) e3))
      (NNRCUnop OpFlatten (NNRCFor y e1 (flatten_for_push b x e3))).
  Proof.
    intros Hfresh h cenv env _ _.
    unfold nnrc_eval.
    rewrite (flatten_for_leaf_eval h cenv env x _ e3).
    rewrite (flatten_for_leaf_eval h cenv env y e1 b).
    rewrite (flatten_for_leaf_eval h cenv env y e1 (flatten_for_push b x e3)).
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
    destruct d; trivial.
    unfold flatten_for_iter at 2 3.
    set (g := fun z => match nnrc_core_eval h cenv ((x, z) :: env) (nnrc_to_nnrc_base e3) with
                       | Some (dcoll r) => Some r
                       | _ => None
                       end).
    set (f := fun z => match nnrc_core_eval h cenv ((y, z) :: env) (nnrc_to_nnrc_base b) with
                       | Some (dcoll r) => Some r
                       | _ => None
                       end).
    transitivity (lift dcoll (olift (lift_flat_map g) (lift_flat_map f l))).
    { destruct (lift_flat_map f l); reflexivity. }
    rewrite flatten_for_lift_flat_map_assoc.
    f_equal.
    apply lift_flat_map_ext; intros d _; unfold f.
    rewrite flatten_for_push_eval by (intros; apply Hfresh; simpl; auto).
    unfold flatten_for_iter.
    destruct (nnrc_core_eval h cenv ((y, d) :: env) (nnrc_to_nnrc_base b)) as [r| ]; trivial.
    destruct r; trivial; simpl.
    symmetry; erewrite (lift_flat_map_ext _ g l0).
    - destruct (lift_flat_map g l0); reflexivity.
    - intros z _; unfold g.
      rewrite (flatten_for_eval_under h cenv env x y z d e3)
        by (apply Hfresh; simpl; auto).
      reflexivity.
  Qed.

  (** ** Reading the fields of a let-bound record at their source

      [let x = [f₁:v₁] ⊕ … ⊕ [fₙ:vₙ] in e ≡ let x = [f₁:v₁] ⊕ … ⊕ [fₙ:vₙ] in e[x.fᵢ := vᵢ]] *)

  (** The fields of a tree of record constructions, from left to right. *)
  Fixpoint nnrc_let_rec_dots_fields (e:nnrc) : option (list (string * nnrc)) :=
    match e with
    | NNRCBinop OpRecConcat e1 e2 =>
      match nnrc_let_rec_dots_fields e1, nnrc_let_rec_dots_fields e2 with
      | Some l1, Some l2 => Some (l1 ++ l2)
      | _, _ => None
      end
    | NNRCUnop (OpRec f) e1 => Some ((f, e1) :: nil)
    | _ => None
    end.

  (** A variable, a constant, or a field path on one of them: an expression
      that can be copied at no cost. *)
  Fixpoint nnrc_let_rec_dots_cheap (e:nnrc) : bool :=
    match e with
    | NNRCVar _ => true
    | NNRCConst _ => true
    | NNRCUnop (OpDot _) e1 => nnrc_let_rec_dots_cheap e1
    | _ => false
    end.

  (** [nnrc_let_rec_dots_replace x fields stop e] replaces in [e] every [x.f]
      by the expression of [f] in [fields]. It does not go under a binder of [x]
      or of a variable of [stop], nor inside a group-by. *)
  Fixpoint nnrc_let_rec_dots_replace
           (x:var) (fields:list (string * nnrc)) (stop:list var) (e:nnrc) : nnrc :=
    let repl := nnrc_let_rec_dots_replace x fields stop in
    let hides (y:var) : bool :=
        if string_dec y x then true
        else if in_dec string_dec y stop then true else false
    in
    match e with
    | NNRCGetConstant _ => e
    | NNRCVar _ => e
    | NNRCConst _ => e
    | NNRCBinop b e1 e2 => NNRCBinop b (repl e1) (repl e2)
    | NNRCUnop u e1 =>
      match u, e1 with
      | OpDot f, NNRCVar y =>
        if string_dec y x
        then match assoc_lookupr string_dec fields f with
             | Some v => v
             | None => e
             end
        else e
      | _, _ => NNRCUnop u (repl e1)
      end
    | NNRCLet y e1 e2 =>
      NNRCLet y (repl e1) (if hides y then e2 else repl e2)
    | NNRCFor y e1 e2 =>
      NNRCFor y (repl e1) (if hides y then e2 else repl e2)
    | NNRCIf e1 e2 e3 => NNRCIf (repl e1) (repl e2) (repl e3)
    | NNRCEither ed xl el xr er =>
      NNRCEither (repl ed)
                 xl (if hides xl then el else repl el)
                 xr (if hides xr then er else repl er)
    | NNRCGroupBy _ _ _ => e
    end.

  (** *** Correctness of the replacement *)

  (** A free variable of a leaf of a record tree is free in the tree. *)
  Lemma nnrc_let_rec_dots_fields_free_vars t fields :
    nnrc_let_rec_dots_fields t = Some fields ->
    forall v e, In e (map snd fields) -> In v (nnrc_free_vars e) ->
                In v (nnrc_free_vars t).
  Proof.
    revert fields; induction t; intros fields H z e ine inv;
      simpl in H; try discriminate.
    - destruct b; try discriminate.
      destruct (nnrc_let_rec_dots_fields t1) as [l1| ]; [ | discriminate ].
      destruct (nnrc_let_rec_dots_fields t2) as [l2| ]; [ | discriminate ].
      inversion H; subst; clear H.
      rewrite map_app, in_app_iff in ine.
      simpl; rewrite in_app_iff.
      destruct ine as [ine|ine].
      + left; eapply IHt1; eauto.
      + right; eapply IHt2; eauto.
    - destruct u; try discriminate.
      inversion H; subst; clear H.
      destruct ine as [<-|[]]; trivial.
  Qed.

  Lemma let_rec_dots_lift_map_app {A B} (f:A->option B) l1 l2 :
    lift_map f (l1 ++ l2)
    = match lift_map f l1, lift_map f l2 with
      | Some d1, Some d2 => Some (d1 ++ d2)
      | _, _ => None
      end.
  Proof.
    induction l1; simpl.
    - destruct (lift_map f l2); trivial.
    - destruct (f a); trivial.
      rewrite IHl1.
      destruct (lift_map f l1); trivial.
      destruct (lift_map f l2); trivial.
  Qed.

  Lemma let_rec_dots_lift_map_length {A B} (f:A->option B) l l' :
    lift_map f l = Some l' -> length l' = length l.
  Proof.
    revert l'; induction l; simpl; intros l' H.
    - inversion H; reflexivity.
    - destruct (f a); [ | discriminate ].
      destruct (lift_map f l); simpl in H; [ | discriminate ].
      inversion H; simpl; f_equal; auto.
  Qed.

  Lemma let_rec_dots_combine_app {A B} (l1 l2:list A) (m1 m2:list B) :
    length l1 = length m1 ->
    combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
  Proof.
    revert m1; induction l1; intros [|b m1]; simpl; intros; try discriminate; trivial.
    f_equal; auto.
  Qed.

  (** The value of a tree of record constructions: the values of its leaves
      are computed, and each field of the record holds the value of its leaf. *)
  Lemma nnrc_let_rec_dots_tree_eval h cenv env t fields :
    nnrc_let_rec_dots_fields t = Some fields ->
    match lift_map (fun fe => @nnrc_eval _ h cenv env (snd fe)) fields with
    | Some ds =>
      exists r, @nnrc_eval _ h cenv env t = Some (drec r)
                /\ forall f, assoc_lookupr ODT_eqdec r f
                             = assoc_lookupr ODT_eqdec (combine (map fst fields) ds) f
    | None => @nnrc_eval _ h cenv env t = None
    end.
  Proof.
    revert fields; induction t; intros fields H; simpl in H; try discriminate.
    - destruct b; try discriminate.
      destruct (nnrc_let_rec_dots_fields t1) as [l1| ]; [ | discriminate ].
      destruct (nnrc_let_rec_dots_fields t2) as [l2| ]; [ | discriminate ].
      inversion H; subst; clear H.
      specialize (IHt1 _ eq_refl); specialize (IHt2 _ eq_refl).
      rewrite let_rec_dots_lift_map_app, map_app.
      assert (E: @nnrc_eval _ h cenv env (NNRCBinop OpRecConcat t1 t2)
                 = olift2 (fun d1 d2 => binary_op_eval h OpRecConcat d1 d2)
                          (@nnrc_eval _ h cenv env t1) (@nnrc_eval _ h cenv env t2))
        by reflexivity.
      rewrite E; clear E.
      destruct (lift_map (fun fe => nnrc_eval env (snd fe)) l1) as [ds1| ] eqn:E1.
      + destruct IHt1 as [r1 [Ht1 Hr1]]; rewrite Ht1.
        destruct (lift_map (fun fe => nnrc_eval env (snd fe)) l2) as [ds2| ] eqn:E2.
        * destruct IHt2 as [r2 [Ht2 Hr2]]; rewrite Ht2; cbn [olift2 binary_op_eval].
          eexists; split; [ reflexivity | ].
          intros f.
          unfold rec_concat_sort.
          eapply eq_trans; [ apply assoc_lookupr_drec_sort | ].
          rewrite let_rec_dots_combine_app
            by (rewrite length_map; symmetry; eapply let_rec_dots_lift_map_length; eauto).
          etransitivity; [ apply assoc_lookupr_app | ]; symmetry;
            etransitivity; [ apply assoc_lookupr_app | ]; rewrite Hr1, Hr2; reflexivity.
        * rewrite IHt2; reflexivity.
      + rewrite IHt1; reflexivity.
    - destruct u; try discriminate.
      inversion H; subst; clear H.
      simpl.
      unfold nnrc_eval; simpl.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base t)); simpl; trivial.
      eexists; split; reflexivity.
  Qed.

  (** A field of the list and the field of the same name in the values of the
      list hold matching expression and value. *)
  Lemma let_rec_dots_lookup_values {A B} (g:string*A -> option B) fields ds f v
        (dec:forall a b:string, {a = b} + {a <> b}) :
    lift_map g fields = Some ds ->
    assoc_lookupr string_dec fields f = Some v ->
    exists d, assoc_lookupr dec (combine (map fst fields) ds) f = Some d
              /\ g (f,v) = Some d.
  Proof.
    revert ds; induction fields as [|[a e] fields IH]; simpl; intros ds Hds Hf;
      [ discriminate | ].
    destruct (g (a,e)) as [d0| ] eqn:Eg; [ | discriminate ].
    destruct (lift_map g fields) as [ds'| ] eqn:Eds; simpl in Hds; [ | discriminate ].
    inversion Hds; subst ds; clear Hds; simpl.
    destruct (assoc_lookupr string_dec fields f) as [v'| ] eqn:Ef.
    - inversion Hf; subst v'.
      destruct (IH ds' eq_refl eq_refl) as [d [H1 H2]].
      exists d; rewrite H1; auto.
    - assert (N: assoc_lookupr dec (combine (map fst fields) ds') f = None).
      { apply assoc_lookupr_none_nin in Ef.
        apply assoc_lookupr_nin_none.
        intros inn; apply Ef.
        unfold domain in *; rewrite in_map_iff in inn.
        destruct inn as [[k d] [<- inn]].
        apply in_combine_l in inn; trivial. }
      rewrite N.
      destruct (string_dec f a); [ | discriminate ].
      inversion Hf; subst.
      exists d0; split; trivial.
      destruct (dec a a); congruence.
  Qed.

  (** Bindings of variables that are not free in [e] do not change its value. *)
  Lemma let_rec_dots_eval_remove h cenv (news env:bindings) e :
    (forall v, In v (domain news) -> ~ In v (nnrc_free_vars e)) ->
    @nnrc_eval _ h cenv (news ++ env) e = @nnrc_eval _ h cenv env e.
  Proof.
    induction news as [|[v d] news IH]; intros H; trivial.
    simpl app.
    etransitivity.
    - apply (@nnrc_eval_remove_free_env _ h cenv nil v d (news ++ env)).
      apply H; simpl; auto.
    - apply IH; intros; apply H; simpl; auto.
  Qed.

  Lemma let_rec_dots_lookup_app {A} (dec:forall a b:string, {a = b} + {a <> b})
        (l1 l2:list (string*A)) v :
    ~ In v (domain l1) -> lookup dec (l1 ++ l2) v = lookup dec l2 v.
  Proof.
    induction l1 as [|[w a] l1 IH]; simpl; intros H; trivial.
    destruct (dec v w); [ | apply IH; tauto ].
    elim H; left; symmetry; assumption.
  Qed.

  (** The replacement keeps the value, in an environment where [x] holds a
      record whose fields are the values of the replacing expressions. *)
  Lemma nnrc_let_rec_dots_replace_eval h cenv x fields stop env r :
    ~ In x stop ->
    (forall f v, assoc_lookupr string_dec fields f = Some v ->
                 (forall w, In w (nnrc_free_vars v) -> In w stop)
                 /\ exists d, assoc_lookupr ODT_eqdec r f = Some d
                              /\ @nnrc_eval _ h cenv env v = Some d) ->
    forall e l1,
      ~ In x (domain l1) ->
      (forall v, In v (domain l1) -> ~ In v stop) ->
      @nnrc_eval _ h cenv (l1 ++ (x,drec r) :: env) (nnrc_let_rec_dots_replace x fields stop e)
      = @nnrc_eval _ h cenv (l1 ++ (x,drec r) :: env) e.
  Proof.
    intros Hx Hfields.
    induction e; intros l1 Hl1x Hl1; cbn [nnrc_let_rec_dots_replace]; trivial.
    - specialize (IHe1 l1 Hl1x Hl1); specialize (IHe2 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1, IHe2; reflexivity.
    - assert (Hrec: @nnrc_eval _ h cenv (l1 ++ (x,drec r) :: env)
                               (NNRCUnop u (nnrc_let_rec_dots_replace x fields stop e))
                    = @nnrc_eval _ h cenv (l1 ++ (x,drec r) :: env) (NNRCUnop u e)).
      { specialize (IHe l1 Hl1x Hl1).
        unfold nnrc_eval in *; simpl; rewrite IHe; reflexivity. }
      destruct u; try exact Hrec.
      destruct e; try exact Hrec.
      destruct (string_dec v x); trivial.
      subst v.
      match goal with
      | |- context [match ?a with _ => _ end] => destruct a as [w| ] eqn:E
      end; [ | reflexivity ].
      destruct (Hfields _ _ E) as [Fw [d [Hr Hw]]].
      transitivity (Some d).
      + change ((x,drec r) :: env) with (((x,drec r) :: nil) ++ env).
        rewrite app_assoc.
        rewrite let_rec_dots_eval_remove; [ exact Hw | ].
        intros z; unfold domain; rewrite map_app, in_app_iff; simpl.
        intros [inz|[<-|[]]] infv.
        * apply (Hl1 z); auto.
        * auto.
      + unfold nnrc_eval; simpl.
        rewrite (let_rec_dots_lookup_app _ l1 ((x,drec r) :: env) x Hl1x); simpl.
        match goal with
        | |- context [if ?c then _ else _] => destruct c; [ | congruence ]
        end.
        simpl; unfold edot; symmetry; exact Hr.
    - specialize (IHe1 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1.
      destruct (nnrc_core_eval h cenv (l1 ++ (x,drec r) :: env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
      destruct (string_dec v x); trivial.
      destruct (in_dec string_dec v stop); trivial.
      apply (IHe2 ((v,d) :: l1)).
      + simpl; intros [?|?]; [ congruence | tauto ].
      + simpl; intros w [<-|inw]; auto.
    - specialize (IHe1 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1.
      destruct (nnrc_core_eval h cenv (l1 ++ (x,drec r) :: env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
      destruct d; trivial.
      f_equal; apply lift_map_ext; intros d _.
      destruct (string_dec v x); trivial.
      destruct (in_dec string_dec v stop); trivial.
      apply (IHe2 ((v,d) :: l1)).
      + simpl; intros [?|?]; [ congruence | tauto ].
      + simpl; intros w [<-|inw]; auto.
    - specialize (IHe1 l1 Hl1x Hl1).
      specialize (IHe2 l1 Hl1x Hl1).
      specialize (IHe3 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1, IHe2, IHe3; reflexivity.
    - specialize (IHe1 l1 Hl1x Hl1).
      unfold nnrc_eval in *; simpl; rewrite IHe1.
      destruct (nnrc_core_eval h cenv (l1 ++ (x,drec r) :: env) (nnrc_to_nnrc_base e1)) as [d| ]; trivial.
      destruct d; trivial.
      + destruct (string_dec v x); trivial.
        destruct (in_dec string_dec v stop); trivial.
        apply (IHe2 ((v,d) :: l1)).
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
      + destruct (string_dec v0 x); trivial.
        destruct (in_dec string_dec v0 stop); trivial.
        apply (IHe3 ((v0,d) :: l1)).
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
  Qed.

  (** [let x = T in e ≡ let x = T in e[x.fᵢ := vᵢ]], where [T] is a tree of
      record constructions [[fᵢ:vᵢ]] in which [x] is not free. *)
  Lemma nnrc_let_rec_dots_law x t body fields :
    nnrc_let_rec_dots_fields t = Some fields ->
    ~ In x (nnrc_free_vars t) ->
    nnrc_eq (NNRCLet x t body)
            (NNRCLet x t (nnrc_let_rec_dots_replace x fields (nnrc_free_vars t) body)).
  Proof.
    intros Ht Hx h cenv env _ _.
    assert (E: forall b, @nnrc_eval _ h cenv env (NNRCLet x t b)
                         = match @nnrc_eval _ h cenv env t with
                           | Some d => @nnrc_eval _ h cenv ((x,d)::env) b
                           | None => None
                           end) by reflexivity.
    rewrite !E; clear E.
    pose proof (nnrc_let_rec_dots_tree_eval h cenv env t fields Ht) as Htree.
    destruct (lift_map (fun fe => nnrc_eval env (snd fe)) fields) as [ds| ] eqn:Eds;
      [ | rewrite Htree; reflexivity ].
    destruct Htree as [r [Et Hr]]; rewrite Et.
    symmetry.
    apply (fun H1 H2 => nnrc_let_rec_dots_replace_eval
                          h cenv x fields (nnrc_free_vars t) env r H1 H2 body nil);
      [ exact Hx | | simpl; tauto | simpl; tauto ].
    intros f v Hf; split.
    - intros w inw.
      apply (nnrc_let_rec_dots_fields_free_vars t fields Ht w v); trivial.
      apply assoc_lookupr_in in Hf.
      apply (in_map snd) in Hf; trivial.
    - destruct (let_rec_dots_lookup_values _ fields ds f v ODT_eqdec Eds Hf) as [d [H1 H2]].
      exists d; split; trivial.
      etransitivity; [ apply Hr | exact H1 ].
  Qed.

End NNRCRewrite.

Global Hint Rewrite @sigma_to_if : nnrc_rew.
(* Global Hint Rewrite subst_var_preserves : nnrc_rew. *)

