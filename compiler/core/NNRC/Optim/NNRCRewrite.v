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
Require Import BinInt.
Require Import List.
Require Import ListSet.
Require Import Arith.
Require Import EquivDec.
Require Import Utils.
Require Import DataRuntime.
Require Import cNNRCRuntime.
Require Import NNRC.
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

