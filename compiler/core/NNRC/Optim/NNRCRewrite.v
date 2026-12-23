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

End NNRCRewrite.

Global Hint Rewrite @sigma_to_if : nnrc_rew.
(* Global Hint Rewrite subst_var_preserves : nnrc_rew. *)

