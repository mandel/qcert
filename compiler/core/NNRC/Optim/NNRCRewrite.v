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

  (** ** Loop invariants

      [nnrc_extract_invariant v bound e = Some (e1,e')]: [e1] is the first
      sub-expression of [e] that contains a loop and uses neither a variable
      of [bound] nor a variable bound in [e] above it, and [e'] is [e] with
      the variable [v] at that place. Only one occurrence is taken: two
      occurrences of an expression can have different types. *)

  Definition invariant_vars_disjoint (l1 l2:list var) : bool :=
    forallb (fun x => if in_dec string_eqdec x l2 then false else true) l1.

  Fixpoint nnrc_has_loop (e:nnrc) : bool :=
    match e with
    | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ => false
    | NNRCBinop _ e1 e2 => nnrc_has_loop e1 || nnrc_has_loop e2
    | NNRCUnop _ e1 => nnrc_has_loop e1
    | NNRCLet _ e1 e2 => nnrc_has_loop e1 || nnrc_has_loop e2
    | NNRCFor _ _ _ => true
    | NNRCIf e1 e2 e3 => nnrc_has_loop e1 || nnrc_has_loop e2 || nnrc_has_loop e3
    | NNRCEither e1 _ e2 _ e3 => nnrc_has_loop e1 || nnrc_has_loop e2 || nnrc_has_loop e3
    | NNRCGroupBy _ _ _ => true
    end.

  Fixpoint nnrc_extract_invariant (v:var) (bound:list var) (e:nnrc) : option (nnrc*nnrc) :=
    if nnrc_has_loop e && invariant_vars_disjoint (nnrc_free_vars e) bound
    then Some (e, NNRCVar v)
    else
      match e with
      | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ => None
      | NNRCBinop b e1 e2 =>
        match nnrc_extract_invariant v bound e1 with
        | Some (f,e1') => Some (f, NNRCBinop b e1' e2)
        | None =>
          match nnrc_extract_invariant v bound e2 with
          | Some (f,e2') => Some (f, NNRCBinop b e1 e2')
          | None => None
          end
        end
      | NNRCUnop u e1 =>
        match nnrc_extract_invariant v bound e1 with
        | Some (f,e1') => Some (f, NNRCUnop u e1')
        | None => None
        end
      | NNRCLet x e1 e2 =>
        match nnrc_extract_invariant v bound e1 with
        | Some (f,e1') => Some (f, NNRCLet x e1' e2)
        | None =>
          match nnrc_extract_invariant v (x::bound) e2 with
          | Some (f,e2') => Some (f, NNRCLet x e1 e2')
          | None => None
          end
        end
      | NNRCFor x e1 e2 =>
        match nnrc_extract_invariant v bound e1 with
        | Some (f,e1') => Some (f, NNRCFor x e1' e2)
        | None =>
          match nnrc_extract_invariant v (x::bound) e2 with
          | Some (f,e2') => Some (f, NNRCFor x e1 e2')
          | None => None
          end
        end
      | NNRCIf e1 e2 e3 =>
        match nnrc_extract_invariant v bound e1 with
        | Some (f,e1') => Some (f, NNRCIf e1' e2 e3)
        | None =>
          match nnrc_extract_invariant v bound e2 with
          | Some (f,e2') => Some (f, NNRCIf e1 e2' e3)
          | None =>
            match nnrc_extract_invariant v bound e3 with
            | Some (f,e3') => Some (f, NNRCIf e1 e2 e3')
            | None => None
            end
          end
        end
      | NNRCEither e1 xl e2 xr e3 =>
        match nnrc_extract_invariant v bound e1 with
        | Some (f,e1') => Some (f, NNRCEither e1' xl e2 xr e3)
        | None =>
          match nnrc_extract_invariant v (xl::bound) e2 with
          | Some (f,e2') => Some (f, NNRCEither e1 xl e2' xr e3)
          | None =>
            match nnrc_extract_invariant v (xr::bound) e3 with
            | Some (f,e3') => Some (f, NNRCEither e1 xl e2 xr e3')
            | None => None
            end
          end
        end
      | NNRCGroupBy g sl e1 =>
        match nnrc_extract_invariant v bound e1 with
        | Some (f,e1') => Some (f, NNRCGroupBy g sl e1')
        | None => None
        end
      end.

End NNRCRewrite.

Global Hint Rewrite @sigma_to_if : nnrc_rew.
(* Global Hint Rewrite subst_var_preserves : nnrc_rew. *)


(* Split a hypothesis [nnrc_extract_invariant v bound e = Some _] into the
   cases of the definition *)
Ltac nnrc_extract_cases H :=
  cbn [nnrc_extract_invariant] in H;
  repeat match type of H with
         | context [if ?c then _ else _] =>
           let E := fresh "cond" in destruct c eqn:E
         | context [match nnrc_extract_invariant ?v ?b ?e with _ => _ end] =>
           let E := fresh "ext" in destruct (nnrc_extract_invariant v b e) as [[? ?] | ] eqn:E
         end;
  try discriminate; inversion H; subst; clear H.

Section NNRCExtractInvariant.
  Local Open Scope nnrc_scope.
  Context {fruntime:foreign_runtime}.

  (** ** Loop invariants: properties of [nnrc_extract_invariant] *)

  Lemma invariant_vars_disjoint_not_in l1 l2 y :
    invariant_vars_disjoint l1 l2 = true -> In y l2 -> ~ In y l1.
  Proof.
    unfold invariant_vars_disjoint; intros H iny2 iny1.
    rewrite forallb_forall in H.
    specialize (H y iny1).
    destruct (in_dec string_eqdec y l2); [discriminate | contradiction].
  Qed.

  (** The expression taken out of a loop uses none of the variables of [bound] *)
  Lemma nnrc_extract_invariant_not_bound v (e:nnrc) bound f e' :
    nnrc_extract_invariant v bound e = Some (f,e') ->
    forall y, In y bound -> ~ In y (nnrc_free_vars f).
  Proof.
    revert bound f e'.
    induction e; intros bound f' e' H y iny; nnrc_extract_cases H;
      try (apply andb_prop in cond; destruct cond as [_ dis];
           exact (invariant_vars_disjoint_not_in _ _ _ dis iny));
      eauto using in_cons.
  Qed.

  (** Once [v] holds the value of the expression taken out, the rest
      evaluates as the original expression did. *)
  Lemma nnrc_extract_invariant_eval v (e:nnrc) bound f e' :
    nnrc_extract_invariant v bound e = Some (f,e') ->
    ~ In v (nnrc_free_vars e) ->
    ~ In v (nnrc_bound_vars e) ->
    forall (h:brand_relation_t) cenv env d,
      @nnrc_eval _ h cenv env f = Some d ->
      @nnrc_eval _ h cenv ((v,d)::env) e' = @nnrc_eval _ h cenv env e.
  Proof.
    intros H nfree nbound h cenv.
    revert bound f e' H nfree nbound.
    assert (drop: forall env d a, ~ In v (nnrc_free_vars a) ->
               @nnrc_eval _ h cenv ((v,d)::env) a = @nnrc_eval _ h cenv env a)
      by (intros env d a nin; exact (nnrc_eval_remove_free_env nil v d env a nin)).
    assert (under: forall a a' f x,
               v <> x ->
               ~ In x (nnrc_free_vars f) ->
               (forall env d, @nnrc_eval _ h cenv env f = Some d ->
                         @nnrc_eval _ h cenv ((v,d)::env) a' = @nnrc_eval _ h cenv env a) ->
               forall env d dx,
                 @nnrc_eval _ h cenv env f = Some d ->
                 @nnrc_eval _ h cenv ((x,dx)::(v,d)::env) a' = @nnrc_eval _ h cenv ((x,dx)::env) a).
    { intros a a' f x neq nin IH env d dx evf.
      rewrite <- (IH ((x,dx)::env) d).
      - apply (nnrc_eval_swap_neq nil x dx v d env a'); congruence.
      - rewrite <- evf. exact (nnrc_eval_remove_free_env nil x dx env f nin). }
    assert (keep: forall a x,
               v <> x ->
               ~ In v (remove string_eqdec x (nnrc_free_vars a)) ->
               forall env d dx,
                 @nnrc_eval _ h cenv ((x,dx)::(v,d)::env) a = @nnrc_eval _ h cenv ((x,dx)::env) a).
    { intros a x neq nin env d dx.
      apply (nnrc_eval_remove_free_env ((x,dx)::nil) v d env a).
      intros inn; apply nin; apply remove_in_neq; congruence. }
    induction e; intros bound f' e' H nfree nbound env dv evf;
      nnrc_extract_cases H;
      try (unfold nnrc_eval at 1; simpl; dest_eqdec; [symmetry; exact evf | congruence]);
      simpl in nfree, nbound.
    all: repeat rewrite in_app_iff in nfree; repeat (rewrite in_app_iff in nbound || simpl in nbound).
    all: assert (nb: forall x r e2 e2', nnrc_extract_invariant v (x::r) e2 = Some (f',e2') ->
                    ~ In x (nnrc_free_vars f'))
      by (intros x r a a' E; exact (nnrc_extract_invariant_not_bound v a _ _ _ E x (in_eq _ _))).
    - (* binop, left *)
      pose proof (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (drop env dv e2 ltac:(tauto)) as D.
      unfold nnrc_eval in *; simpl; rewrite IH, D; reflexivity.
    - (* binop, right *)
      pose proof (IHe2 _ _ _ ext0 ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (drop env dv e1 ltac:(tauto)) as D.
      unfold nnrc_eval in *; simpl; rewrite IH, D; reflexivity.
    - (* unop *)
      pose proof (IHe _ _ _ ext nfree nbound env dv evf) as IH.
      unfold nnrc_eval in *; simpl; rewrite IH; reflexivity.
    - (* let, bound expression *)
      rename v0 into x.
      assert (neq: v <> x) by (intro; subst; tauto).
      pose proof (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (fun dx => keep e2 x neq ltac:(tauto) env dv dx) as K.
      unfold nnrc_eval in *; simpl; rewrite IH.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); trivial.
    - (* let, body *)
      rename v0 into x.
      assert (neq: v <> x) by (intro; subst; tauto).
      assert (nine2: ~ In v (nnrc_free_vars e2))
        by (intro; apply nfree; right; apply remove_in_neq; congruence).
      pose proof (fun dx => under e2 n0 f' x neq (nb _ _ _ _ ext0)
                                  (IHe2 _ _ _ ext0 nine2 ltac:(tauto)) env dv dx evf) as U.
      pose proof (drop env dv e1 ltac:(tauto)) as D.
      unfold nnrc_eval in *; simpl; rewrite D.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); trivial.
    - (* for, collection *)
      rename v0 into x.
      assert (neq: v <> x) by (intro; subst; tauto).
      pose proof (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (fun dx => keep e2 x neq ltac:(tauto) env dv dx) as K.
      unfold nnrc_eval in *; simpl; rewrite IH.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [ [] | ]; trivial.
      f_equal; apply lift_map_ext; intros; apply K.
    - (* for, body *)
      rename v0 into x.
      assert (neq: v <> x) by (intro; subst; tauto).
      assert (nine2: ~ In v (nnrc_free_vars e2))
        by (intro; apply nfree; right; apply remove_in_neq; congruence).
      pose proof (fun dx => under e2 n0 f' x neq (nb _ _ _ _ ext0)
                                  (IHe2 _ _ _ ext0 nine2 ltac:(tauto)) env dv dx evf) as U.
      pose proof (drop env dv e1 ltac:(tauto)) as D.
      unfold nnrc_eval in *; simpl; rewrite D.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [ [] | ]; trivial.
      f_equal; apply lift_map_ext; intros; apply U.
    - (* if, condition *)
      pose proof (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (drop env dv e2 ltac:(tauto)) as D2.
      pose proof (drop env dv e3 ltac:(tauto)) as D3.
      unfold nnrc_eval in *; simpl; rewrite IH, D2, D3; reflexivity.
    - (* if, then *)
      pose proof (IHe2 _ _ _ ext0 ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (drop env dv e1 ltac:(tauto)) as D1.
      pose proof (drop env dv e3 ltac:(tauto)) as D3.
      unfold nnrc_eval in *; simpl; rewrite IH, D1, D3; reflexivity.
    - (* if, else *)
      pose proof (IHe3 _ _ _ ext1 ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (drop env dv e1 ltac:(tauto)) as D1.
      pose proof (drop env dv e2 ltac:(tauto)) as D2.
      unfold nnrc_eval in *; simpl; rewrite IH, D1, D2; reflexivity.
    - (* either, scrutinee *)
      rename v0 into xl, v1 into xr.
      assert (neql: v <> xl) by (intro; subst; tauto).
      assert (neqr: v <> xr) by (intro; subst; tauto).
      pose proof (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) env dv evf) as IH.
      pose proof (fun dx => keep e2 xl neql ltac:(tauto) env dv dx) as Kl.
      pose proof (fun dx => keep e3 xr neqr ltac:(tauto) env dv dx) as Kr.
      unfold nnrc_eval in *; simpl; rewrite IH.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [ [] | ]; simpl; trivial.
    - (* either, left branch *)
      rename v0 into xl, v1 into xr.
      assert (neql: v <> xl) by (intro; subst; tauto).
      assert (neqr: v <> xr) by (intro; subst; tauto).
      assert (nine2: ~ In v (nnrc_free_vars e2))
        by (intro; apply nfree; right; left; apply remove_in_neq; congruence).
      pose proof (fun dx => under e2 n0 f' xl neql (nb _ _ _ _ ext0)
                                  (IHe2 _ _ _ ext0 nine2 ltac:(tauto)) env dv dx evf) as U.
      pose proof (drop env dv e1 ltac:(tauto)) as D.
      pose proof (fun dx => keep e3 xr neqr ltac:(tauto) env dv dx) as Kr.
      unfold nnrc_eval in *; simpl; rewrite D.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [ [] | ]; simpl; trivial.
    - (* either, right branch *)
      rename v0 into xl, v1 into xr.
      assert (neql: v <> xl) by (intro; subst; tauto).
      assert (neqr: v <> xr) by (intro; subst; tauto).
      assert (nine3: ~ In v (nnrc_free_vars e3))
        by (intro; apply nfree; right; right; apply remove_in_neq; congruence).
      pose proof (fun dx => under e3 n0 f' xr neqr (nb _ _ _ _ ext1)
                                  (IHe3 _ _ _ ext1 nine3 ltac:(tauto)) env dv dx evf) as U.
      pose proof (drop env dv e1 ltac:(tauto)) as D.
      pose proof (fun dx => keep e2 xl neql ltac:(tauto) env dv dx) as Kl.
      unfold nnrc_eval in *; simpl; rewrite D.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [ [] | ]; simpl; trivial.
    - (* group by *)
      pose proof (IHe _ _ _ ext nfree nbound env dv evf) as IH.
      unfold nnrc_eval in *; cbn [nnrc_to_nnrc_base]; unfold nnrc_group_by.
      cbn [nnrc_core_eval]; rewrite IH.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e)); trivial.
  Qed.

  (** A computation that does not depend on the iteration can be named
      before the loop, provided it has a value there *)
  Lemma nnrc_for_invariant_eval v x e1 e2 f e2' :
    ~ In v (nnrc_free_vars (NNRCFor x e1 e2)) ->
    ~ In v (nnrc_bound_vars (NNRCFor x e1 e2)) ->
    nnrc_extract_invariant v (x::nil) e2 = Some (f,e2') ->
    forall (h:brand_relation_t) cenv env d,
      @nnrc_eval _ h cenv env f = Some d ->
      @nnrc_eval _ h cenv env (NNRCLet v f (NNRCFor x e1 e2'))
      = @nnrc_eval _ h cenv env (NNRCFor x e1 e2).
  Proof.
    intros nfree nbound ext h cenv env d evf.
    simpl in nfree, nbound.
    rewrite in_app_iff in nfree.
    rewrite in_app_iff in nbound.
    assert (neq: v <> x) by (intro; subst; tauto).
    assert (nine2: ~ In v (nnrc_free_vars e2))
      by (intro; apply nfree; right; apply remove_in_neq; congruence).
    assert (nxf: ~ In x (nnrc_free_vars f))
      by exact (nnrc_extract_invariant_not_bound _ _ _ _ _ ext x (in_eq _ _)).
    assert (body: forall dx, @nnrc_eval _ h cenv ((x,dx)::(v,d)::env) e2'
                        = @nnrc_eval _ h cenv ((x,dx)::env) e2).
    { intros dx.
      transitivity (@nnrc_eval _ h cenv ((v,d)::(x,dx)::env) e2').
      - apply (nnrc_eval_swap_neq nil x dx v d env e2'); congruence.
      - apply (nnrc_extract_invariant_eval v e2 _ _ _ ext nine2); [tauto | ].
        rewrite <- evf.
        exact (nnrc_eval_remove_free_env nil x dx env f nxf). }
    assert (coll: @nnrc_eval _ h cenv ((v,d)::env) e1 = @nnrc_eval _ h cenv env e1)
      by (apply (nnrc_eval_remove_free_env nil v d env e1); tauto).
    unfold nnrc_eval in *; simpl.
    rewrite evf, coll.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [ [] | ]; trivial.
    simpl; f_equal; apply lift_map_ext; intros; apply body.
  Qed.

  (** [flatten(let x = e1 in e2) ≡ let x = e1 in flatten(e2)] *)
  Lemma nnrc_flatten_let x (e1 e2:nnrc) :
    nnrc_eq (NNRCUnop OpFlatten (NNRCLet x e1 e2))
            (NNRCLet x e1 (NNRCUnop OpFlatten e2)).
  Proof.
    unfold nnrc_eq; intros ? ? ? ? _.
    unfold nnrc_eval; simpl.
    destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); reflexivity.
  Qed.
End NNRCExtractInvariant.
