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
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import NNRCRewriteUtil.
Require Import NNRCRewrite.
Require Import cNNRCVars.

Section TNNRCRewrite.
  Local Open Scope nnrc_scope.
  (* e ⇒ unshadow(e) *)

  Context {m:basic_model}.
  
  Transparent nnrc_type.
  Transparent nnrc_eval.
  Transparent nnrc_to_nnrc_base.

  Lemma tunshadow_preserves_arrow sep renamer avoid (e:nnrc) :
    tnnrc_rewrites_to e (unshadow sep renamer avoid e).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    rewrite nnrc_unshadow_preserves; reflexivity.
    intros.
    apply nnrc_unshadow_type.
    assumption.
  Qed.

  (* [ a : e ].a ≡ e *)

  Lemma tdot_of_rec a (e:nnrc) :
    tnnrc_rewrites_to (NNRCUnop (OpDot a) (NNRCUnop (OpRec a) e)) e.
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - rewrite dot_of_rec; reflexivity.
    - intros.
      unfold nnrc_type, nnrc_to_nnrc_base in *.
      nnrc_inverter.
      unfold tdot, edot in *; simpl in * .
      nnrc_inverter.
      trivial.
  Qed.

  (* nth [ e ] 0 ≡ left e *)

  Lemma tnth0_bag (e:nnrc) :
    tnnrc_rewrites_to (NNRCBinop OpBagNth (NNRCUnop OpBag e) (NNRCConst (dnat 0)))
                      (NNRCUnop OpLeft e).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nth0_bag.
    - intros.
      unfold nnrc_type, nnrc_eval in *.
      simpl in *.
      nnrc_core_inverter.
      econstructor; [|eauto].
      inversion H4.
      rtype_equalizer; subst.
      econstructor.
  Qed.

  (* nth [ ] 0 ≡ none *)

  Lemma tnth0_nil :
    tnnrc_rewrites_to (NNRCBinop OpBagNth (NNRCConst (dcoll nil)) (NNRCConst (dnat 0)))
                      (NNRCConst dnone).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nth0_nil.
    - intros.
      unfold nnrc_type, nnrc_eval in *.
      simpl in *.
      nnrc_core_inverter.
      inversion H4.
      rtype_equalizer; subst.
      repeat econstructor.
  Qed.
    
  (* (e₁ ⊕ [ a : e₂ ]).a ≡ e₂ *)

  Lemma tnnrc_dot_of_concat_rec_eq_arrow a (e1 e2:nnrc) :
    tnnrc_rewrites_to (NNRCUnop (OpDot a) (NNRCBinop OpRecConcat e1 (NNRCUnop (OpRec a) e2))) e2.
  Proof.
    red; intros ? ? ? typ1.
    split.
    - nnrc_inverter.
      unfold tdot,edot,rec_concat_sort in H0.
      rewrite assoc_lookupr_drec_sort in H0.
      rewrite (assoc_lookupr_app τ₁ ((s, s0) :: nil)) in H0.
      simpl in H0.
      nnrc_inverter. trivial.
    - intros.
      unfold nnrc_eval in *.
      unfold nnrc_type in *.
      simpl in *.
      nnrc_core_inverter.
      nnrc_core_input_well_typed.
      dtype_inverter.
      unfold edot.
      rewrite assoc_lookupr_drec_sort.
      rewrite (assoc_lookupr_app _ ((s, _) :: nil)).
      simpl.
      nnrc_core_inverter.
      trivial.
  Qed.

  (* a₁ <> a₂ -> (e₁ ⊕ [ a₂ : e₂ ]).a₁ ≡ e₁.a₁ *)

  Lemma tnnrc_dot_of_concat_rec_neq_arrow a1 a2 (e1 e2:nnrc) :
    a1 <> a2 ->
    tnnrc_rewrites_to (NNRCUnop (OpDot a1) (NNRCBinop OpRecConcat e1 (NNRCUnop (OpRec a2) e2))) (NNRCUnop (OpDot a1) e1).
  Proof.
    red; intros neq ? ? ? typ1.
    nnrc_inverter.
    rewrite tdot_rec_concat_sort_neq in H0 by auto.
    unfold tdot, edot in H0.
    rewrite assoc_lookupr_drec_sort in H0.
    split.
    - econstructor; eauto 2.
      econstructor; eauto 2.
    - intros.
      unfold nnrc_eval in *.
      unfold nnrc_type in *.
      simpl in *.
      nnrc_inverter.
      nnrc_core_input_well_typed.
      dtype_inverter.
      unfold edot.
      rewrite assoc_lookupr_drec_sort.
      rewrite (assoc_lookupr_app _ ((s, _) :: nil)).
      simpl.
      destruct (string_eqdec a1 s); [congruence | ].
      trivial.
  Qed.

  (* a₁ <> a₂ -> [ a₁ : e₁ ] ⊗ [ a₂ : e₂ ] ≡ [ a₁ : e₁ ] ⊕ [ a₂ : e₂ ] *)

  Lemma tnnrc_merge_concat_to_concat_arrow a1 a2 p1 p2:
    a1 <> a2 ->
    tnnrc_rewrites_to (‵[| (a1, p1)|] ⊗ ‵[| (a2, p2)|]) (‵{|‵[| (a1, p1)|] ⊕ ‵[| (a2, p2)|]|}).
  Proof.
    intros.
    unfold nnrc_eval in *.
    unfold nnrc_type in *.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrc_merge_concat_to_concat; trivial.
    - intros ? ? ? typ.
      nnrc_inverter.
      econstructor.
      + econstructor.
      + econstructor; econstructor; try econstructor; eauto 2.
        unfold merge_bindings in H2.
        match_destr_in H2.
        injection H2; trivial.
     Unshelve.
     solve[eauto].   
     solve[eauto].
  Qed.

  (* [] ⊕ e ≡ e *)
  Lemma tconcat_of_nil_l_arrow (e:nnrc) :
    tnnrc_rewrites_to (NNRCBinop OpRecConcat (NNRCConst (drec nil)) e) e.
  Proof.
    red; simpl.
    unfold nnrc_eval, nnrc_type.
    intros ??? typ.
    invcs typ.
    invcs H5; simpl in *.
    invcs H3.
    apply dtrec_closed_inv in H1.
    invcs H1.
    split.
    - revert pf3.
      rewrite rec_concat_sort_nil_l.
      rewrite (sort_sorted_is_id _ pf2); intros.
      erewrite Rec_pr_irrel; eauto.
    - intros.
      match_option.
      destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ H H0 H6)
        as [xout [xeval xtype]]; rewrite xeval in *; simpl.
      invcs eqq.
      dtype_inverter.
      rewrite sort_sorted_is_id; trivial.
      apply data_type_normalized in xtype.
      invcs xtype; trivial.
  Qed.

  (* e ⊕ [] ≡ e *)
  Lemma tconcat_of_nil_r_arrow (e:nnrc) :
    tnnrc_rewrites_to (NNRCBinop OpRecConcat e (NNRCConst (drec nil))) e.
  Proof.
    red; simpl.
    unfold nnrc_eval, nnrc_type.
    intros ??? typ.
    invcs typ.
    invcs H6; simpl in *.
    invcs H3.
    apply dtrec_closed_inv in H1.
    invcs H1.
    split.
    - revert pf3.
      rewrite rec_concat_sort_nil_r.
      rewrite (sort_sorted_is_id _ pf1); intros.
      erewrite Rec_pr_irrel; eauto.
    - intros.
      unfold olift2.
      match_option.
      destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ H H0 H5)
        as [xout [xeval xtype]]; rewrite xeval in *; simpl.
      invcs eqq.
      dtype_inverter.
      rewrite app_nil_r.
      rewrite sort_sorted_is_id; trivial.
      apply data_type_normalized in xtype.
      invcs xtype; trivial.
  Qed.
  
    (* [] ⊗ e ≡ {e} *)
  Lemma tmerge_of_nil_l_arrow (e:nnrc) :
    tnnrc_rewrites_to (NNRCBinop OpRecMerge (NNRCConst (drec nil)) e) (NNRCUnop OpBag e).
  Proof.
    red; simpl.
    unfold nnrc_eval, nnrc_type.
    intros ??? typ.
    invcs typ.
    invcs H5; simpl in *.
    invcs H3.
    - apply dtrec_closed_inv in H1.
      invcs H1.
      rewrite merge_bindings_nil_l in H.
      rewrite sort_sorted_is_id in H by trivial.
      invcs H.
      split.
      + econstructor; eauto.
        erewrite Rec_pr_irrel; econstructor.
      + intros.
        match_option.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ H H0 H6)
          as [xout [xeval xtype]]; rewrite xeval in *; simpl.
        invcs eqq.
        dtype_inverter.
        apply data_type_normalized in xtype.
        invcs xtype; trivial.
        unfold rec_concat_sort; simpl.
        rewrite sort_sorted_is_id; trivial.
    - invcs H1.
      invcs H7.
      rtype_equalizer; subst.
      apply sublist_nil_r in H4; subst.
      unfold rec_concat_sort; simpl.
      rewrite merge_bindings_nil_l in H.
      rewrite sort_sorted_is_id in H by trivial.
      invcs H.
      split.
      + econstructor; eauto.
        erewrite Rec_pr_irrel; econstructor.
      + intros.
        match_option.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ H H0 H6)
          as [xout [xeval xtype]]; rewrite xeval in *; simpl.
        invcs eqq.
        dtype_inverter.
        apply data_type_normalized in xtype.
        invcs xtype; trivial.
        unfold rec_concat_sort; simpl.
        rewrite sort_sorted_is_id; trivial.
  Qed.

  (* e ⊗ [] ≡ {e} *)
  Lemma tmerge_of_nil_r_arrow (e:nnrc) :
    tnnrc_rewrites_to (NNRCBinop OpRecMerge e (NNRCConst (drec nil))) (NNRCUnop OpBag e).
  Proof.
    red; simpl.
    unfold nnrc_eval, nnrc_type.
    intros ??? typ.
    invcs typ.
    invcs H6; simpl in *.
    invcs H3.
    - apply dtrec_closed_inv in H1.
      invcs H1.
      rewrite merge_bindings_nil_r in H.
      rewrite sort_sorted_is_id in H by trivial.
      invcs H.
      split.
      + econstructor; eauto.
        erewrite Rec_pr_irrel; econstructor.
      + intros.
        unfold olift2.
        match_option.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ H H0 H5)
          as [xout [xeval xtype]]; rewrite xeval in *; simpl.
        invcs eqq.
        dtype_inverter.
        rewrite merge_bindings_nil_r.
        apply data_type_normalized in xtype.
        invcs xtype; trivial.
        unfold rec_concat_sort; simpl.
        rewrite sort_sorted_is_id; trivial.
    - invcs H1.
      invcs H7.
      rtype_equalizer; subst.
      apply sublist_nil_r in H4; subst.
      rewrite merge_bindings_nil_r in H.
      rewrite sort_sorted_is_id in H by trivial.
      invcs H.
      split.
      + econstructor; eauto.
        erewrite Rec_pr_irrel; econstructor.
      + intros.
        unfold olift2.
        match_option.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ H H0 H5)
          as [xout [xeval xtype]]; rewrite xeval in *; simpl.
        invcs eqq.
        dtype_inverter.
        rewrite merge_bindings_nil_r.
        apply data_type_normalized in xtype.
        invcs xtype; trivial.
        unfold rec_concat_sort; simpl.
        rewrite sort_sorted_is_id; trivial.
  Qed.

  (* { e | x ∈ {} } ≡ {} *)

  Lemma tfor_nil_arrow x e :
    tnnrc_rewrites_to (NNRCFor x ‵{||} e) ‵{||}.
  Proof.
    unfold nnrc_eval in *.
    unfold nnrc_type in *.
    apply nnrc_rewrites_typed_with_untyped.
    - apply for_nil.
    - intros.
      nnrc_inverter.
      econstructor.
      simpl.
      repeat econstructor.
  Qed.

  (* { e₁ | $t ∈ {e₁} } ≡ { LET $t := e₁ IN e₂ } *)

  Lemma tfor_singleton_to_let_arrow x e1 e2:
    tnnrc_rewrites_to (NNRCFor x (NNRCUnop OpBag e1) e2)
            (NNRCUnop OpBag (NNRCLet x e1 e2)).
  Proof.
    unfold nnrc_eval in *.
    unfold nnrc_type in *.
    apply nnrc_rewrites_typed_with_untyped.
    - apply for_singleton_to_let.
    - intros.
      nnrc_inverter.
      econstructor.
      + econstructor.
      + econstructor; eauto.
  Qed.

  (* ♯flatten({}) ≡ {} *)

  Lemma tflatten_nil_nnrc_arrow  :
    tnnrc_rewrites_to (♯flatten(‵{||})) ‵{||}.
  Proof.
    unfold nnrc_eval in *.
    unfold nnrc_type in *.
    apply nnrc_rewrites_typed_with_untyped.
    - apply flatten_nil_nnrc.
    - intros ? ? ? typ.
      nnrc_inverter.
      repeat (econstructor; simpl).
  Qed.

  (* ♯flatten({e}) ≡ e *)

  Lemma tflatten_singleton_nnrc_arrow e :
    tnnrc_rewrites_to (♯flatten(‵{| e |})) e.
  Proof.
    red; intros; simpl.
    unfold nnrc_eval in *.
    unfold nnrc_type in *.
    nnrc_inverter.
    split; trivial.
    intros.
    nnrc_core_input_well_typed.
    dtype_inverter.
    rewrite app_nil_r.
    trivial.
  Qed.

  (*  $t₁ ∉ free(e₃) ->
      { e₃ | $t₂ ∈ ♯flatten({ e₂ ? {ee} : {} | $t₁ ∈ e₁ }) }
        ≡ ♯flatten({ e₂ ? { LET $t₂ := ee IN e₃ } : {} | $t₁ ∈ e₁ }) *)
  Lemma tmap_sigma_fusion_arrow (v1 v2:var) ee (e1 e2 e3:nnrc) :
    ~ In v1 (nnrc_free_vars e3) ->
    tnnrc_rewrites_to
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
    intros.
    unfold nnrc_eval in *.
    unfold nnrc_type in *.
    apply nnrc_rewrites_typed_with_untyped.
    - rewrite (map_sigma_fusion e1 e2 e3 ee v1 v2 H); reflexivity.
    - intros.
      nnrc_inverter.
      fold nnrc_to_nnrc_base in *.
      repeat (econstructor; eauto 2).
      + generalize (@nnrc_type_remove_free_env _ τcenv ((v2, τ₁)::nil) v1 τ₁1 τenv e3 τ₂ H); intros nt.
        simpl in nt.
        rewrite nt.
        trivial.
  Qed.

  (* { e₃ | $t₂ ∈ ♯flatten({ e₂ ? {$t₁} : {} | $t₁ ∈ e₁ }) }
       ≡ ♯flatten({ e₂ ? { LET $t₂ := $t₁ IN e₃ } : {} | $t₁ ∈ e₁ }) *)
  Lemma tmap_sigma_fusion_samevar_arrow (v1:var) e (e1 e2 e3:nnrc) :
    tnnrc_rewrites_to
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
    intros.
    unfold nnrc_eval in *.
    unfold nnrc_type in *.
    apply nnrc_rewrites_typed_with_untyped.
    - rewrite (map_sigma_fusion_samevar e1 e2 e3 e v1); reflexivity.
    - intros.
      nnrc_inverter.
      fold nnrc_to_nnrc_base in *.
      econstructor; [econstructor; eauto | ].
      econstructor; eauto.
      econstructor; eauto.
      + econstructor; [econstructor; eauto | ].
        econstructor; eauto.
        eapply nnrc_type_lookup_equiv_prop; eauto.
        red; simpl; intros.
        destruct (string_eqdec x v1); simpl; trivial.
      + econstructor; simpl.
        repeat econstructor.
  Qed.

  (* bound(e2) ∩ free(e1) = ∅ ->
       LET $t := e₁ IN e₂ ≡ e₂[$t ↦ e₁] *)

  Lemma tlet_inline_disjoint_arrow x e1 e2 :
    disjoint (nnrc_bound_vars e2) (nnrc_free_vars e1) ->
    tnnrc_rewrites_to
      (NNRCLet x e1 e2)
      (nnrc_subst e2 x e1).
  Proof.
    red; simpl; intros.
    nnrc_inverter.
    split.
    - generalize (@nnrc_type_cons_subst_disjoint _  τcenv); intro Hdisjoint.
      eapply Hdisjoint; eauto.
    - intros.
      generalize (@nnrc_eval_cons_subst_disjoint _ brand_relation_brands); intro Hdisjoint.
      unfold nnrc_eval in *.
      unfold nnrc_type in *.
      nnrc_inverter.
      simpl in *.
      nnrc_core_input_well_typed.
      erewrite <- Hdisjoint; eauto.
  Qed.

  (* LET $t := e₁ IN e₂ ≡ rename(e₂,free(e₁))[$t ↦ e₁] *)

  Lemma tlet_inline_arrow sep renamer x e1 e2 :
    tnnrc_rewrites_to
      (NNRCLet x e1 e2)
      (nnrc_subst (unshadow sep renamer (nnrc_free_vars e1) e2) x e1).
  Proof.
    transitivity (NNRCLet x e1 (unshadow sep renamer (nnrc_free_vars e1) e2)).
    - apply tproper_NNRCLet; trivial.
      + reflexivity.
      + apply tunshadow_preserves_arrow.
    - apply tlet_inline_disjoint_arrow.
      unfold disjoint.
      intros.
      apply (unshadow_avoid _ _ _ _ _ H0 H).
  Qed.

  (* { e₀ | $t ∈ IF e₁ THEN e₂ ELSE e₃ }
       ≡ IF e1 THEN { e₀ | $t ∈ e₂ } ELSE  { e₀ | $t ∈ e₃ } *)

  Lemma tfor_over_if_arrow x e1 e2  e3 ebody :
    tnnrc_rewrites_to (NNRCFor x (NNRCIf e1 e2 e3) ebody)
                     (NNRCIf e1 (NNRCFor x e2 ebody)
                            (NNRCFor x e3 ebody)).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply for_over_if.
    - intros ? ? ? typ.
      nnrc_inverter.
      repeat (econstructor; eauto 2).
  Qed.

  Lemma tfor_over_either_disjoint_arrow x e1 xl el xr er ebody:
    disjoint (xl::xr::nil) (nnrc_free_vars ebody) ->
    tnnrc_rewrites_to (NNRCFor x (NNRCEither e1 xl el xr er) ebody)
            (NNRCEither e1
                       xl (NNRCFor x el ebody)
                       xr (NNRCFor x er ebody)).
  Proof.
    intros disj.
    apply nnrc_rewrites_typed_with_untyped.
    - apply for_over_either_disjoint; trivial.
    - intros ? ? ? typ.
      apply disjoint_cons_inv1 in disj.
      destruct disj as [disj nin1].
      apply disjoint_cons_inv1 in disj.
      destruct disj as [_ nin2].
      nnrc_inverter.
      econstructor; eauto 2.
      + econstructor; eauto 2.
        generalize (@nnrc_type_remove_free_env m τcenv ((x,τ₁)::nil) xl τl τenv ebody)
        ; simpl; intros re1; unfold nnrc_eval in *;
        unfold nnrc_type in *; simpl in *; rewrite re1; trivial.
      + econstructor; eauto 2.
        generalize (@nnrc_type_remove_free_env m τcenv ((x,τ₁)::nil) xr τr τenv ebody)
        ; simpl; intros re1; unfold nnrc_eval in *;
        unfold nnrc_type in *; simpl in *; rewrite re1; trivial.
  Qed.

  Lemma tnnrclet_rename_arrow e₁ e₂ x x' :
    ~ In x' (nnrc_free_vars e₂) ->
    ~ In x' (nnrc_bound_vars e₂) ->
    tnnrc_rewrites_to (NNRCLet x e₁ e₂)
            (NNRCLet x' e₁ (nnrc_subst e₂ x (NNRCVar x'))).
  Proof.
    intros nfree nbound.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrclet_rename; trivial.
    - intros.
      nnrc_inverter.
      econstructor; eauto 2.
      generalize (@nnrc_type_cons_subst _ τcenv); intros Hsubst;
      unfold nnrc_eval in *;
      unfold nnrc_type in *; simpl in *; 
      apply Hsubst; trivial.
  Qed.

   Lemma tnnrcfor_rename_arrow e₁ e₂ x x' :
    ~ In x' (nnrc_free_vars e₂) ->
    ~ In x' (nnrc_bound_vars e₂) ->
    tnnrc_rewrites_to (NNRCFor x e₁ e₂)
            (NNRCFor x' e₁ (nnrc_subst e₂ x (NNRCVar x'))).
  Proof.
    intros nfree nbound.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcfor_rename; trivial.
    - intros.
      nnrc_inverter.
      econstructor; eauto 2.
      generalize (@nnrc_type_cons_subst _ τcenv); intros Hsubst;
      unfold nnrc_eval in *;
      unfold nnrc_type in *; simpl in *; 
      apply Hsubst; trivial.
  Qed.
  
  Lemma tnnrceither_rename_l_arrow e1 xl el xr er xl' :
    ~ In xl' (nnrc_free_vars el) ->
    ~ In xl' (nnrc_bound_vars el) ->
    tnnrc_rewrites_to (NNRCEither e1 xl el xr er)
            (NNRCEither e1 xl' (nnrc_subst el xl (NNRCVar xl')) xr er).
  Proof.
    intros nfree nbound.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrceither_rename_l; trivial.
    - intros.
      nnrc_inverter.
      econstructor; eauto 2.
      generalize (@nnrc_type_cons_subst _ τcenv); intros Hsubst;
      unfold nnrc_eval in *;
      unfold nnrc_type in *; simpl in *; 
      apply Hsubst; trivial.
  Qed.

  Lemma tnnrceither_rename_r_arrow e1 xl el xr er xr' :
    ~ In xr' (nnrc_free_vars er) ->
    ~ In xr' (nnrc_bound_vars er) ->
    tnnrc_rewrites_to (NNRCEither e1 xl el xr er)
            (NNRCEither e1 xl el xr' (nnrc_subst er xr (NNRCVar xr'))).
  Proof.
    intros nfree nbound.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrceither_rename_r; trivial.
    - intros.
      nnrc_inverter.
      econstructor; eauto 2.
      generalize (@nnrc_type_cons_subst _ τcenv); intros Hsubst;
      unfold nnrc_eval in *;
      unfold nnrc_type in *; simpl in *; 
      apply Hsubst; trivial.
  Qed.

  Lemma tfor_over_either_arrow sep x e1 xl el xr er ebody:
    tnnrc_rewrites_to (NNRCFor x (NNRCEither e1 xl el xr er) ebody)
            (    let xl' := really_fresh_in sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody in
                 let xr' := really_fresh_in sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody in
              (NNRCEither e1
                       xl' (NNRCFor x (nnrc_subst el xl (NNRCVar xl')) ebody)
                       xr' (NNRCFor x (nnrc_subst er xr (NNRCVar xr')) ebody))).
  Proof.
    simpl.
    transitivity (NNRCFor x (NNRCEither e1
                                       (really_fresh_in sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)
                                       (nnrc_subst el xl (NNRCVar (really_fresh_in sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)))
                                       (really_fresh_in sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)
                                       (nnrc_subst er xr (NNRCVar (really_fresh_in sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)))) ebody).
    - rewrite <- tnnrceither_rename_l_arrow; simpl.
      rewrite <- tnnrceither_rename_r_arrow; simpl.
      reflexivity.
      + intro inn.
        assert (inn2:In (really_fresh_in sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)
                    (nnrc_free_vars er ++ nnrc_bound_vars er))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
      + intro inn.
        assert (inn2:In (really_fresh_in sep xr (nnrc_free_vars er ++ nnrc_bound_vars er) ebody)
                    (nnrc_free_vars er ++ nnrc_bound_vars er))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
      + intro inn.
        assert (inn2:In (really_fresh_in sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)
                    (nnrc_free_vars el ++ nnrc_bound_vars el))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
      + intro inn.
        assert (inn2:In (really_fresh_in sep xl (nnrc_free_vars el ++ nnrc_bound_vars el) ebody)
                    (nnrc_free_vars el ++ nnrc_bound_vars el))
               by (rewrite in_app_iff; intuition).
        apply really_fresh_from_avoid in inn2; trivial.
    - apply tfor_over_either_disjoint_arrow.
      red; simpl; intuition; subst;
        apply really_fresh_from_free in H0; trivial.
  Qed.  

  Lemma tnnrcunop_over_either_arrow op e1 xl el xr er:
    tnnrc_rewrites_to
      (NNRCUnop op (NNRCEither e1 xl el xr er))
      (NNRCEither e1 xl (NNRCUnop op el) xr (NNRCUnop op er)).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcunop_over_either.
    - intros.
      nnrc_inverter.
      repeat (econstructor; eauto 2).
    Qed.

  Lemma tnnrcunop_over_if_arrow op e1 e2 e3:
    tnnrc_rewrites_to
      (NNRCUnop op (NNRCIf e1 e2 e3))
      (NNRCIf e1 (NNRCUnop op e2) (NNRCUnop op e3)).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcunop_over_if.
    - intros.
      nnrc_inverter.
      repeat (econstructor; eauto 2).
    Qed.

  Lemma tnnrcbinop_over_if_left_arrow op e1 e2 e3 e:
    tnnrc_rewrites_to (NNRCBinop op (NNRCIf e1 e2 e3) e)
                      (NNRCIf e1 (NNRCBinop op e2 e) (NNRCBinop op e3 e)).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcbinop_over_if_left.
    - intros.
      nnrc_inverter.
      repeat (econstructor; eauto 2).
  Qed.

  Lemma tnnrcbinop_over_let_left_arrow op x e1 e2 e:
    ~ In x (nnrc_free_vars e) ->
    tnnrc_rewrites_to (NNRCBinop op (NNRCLet x e1 e2) e)
                      (NNRCLet x e1 (NNRCBinop op e2 e)).
  Proof.
    intros.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcbinop_over_let_left.
      assumption.
    - intros.
      inversion H0; subst; clear H0.
      inversion H7; subst; clear H7.
      repeat (econstructor; eauto).
      + generalize (@nnrc_type_remove_free_env _ τcenv nil x τ₁0 τenv e τ₂ H); intros nt.
        simpl in nt.
        rewrite nt.
        trivial.
  Qed.

  (* ♯flatten({ e1 ? { $t1 } : {} | $t1 ∈ { e2 } }) ≡ LET $t1 := e2 IN e1 ? { $t1 } : {} *)

  Lemma tsigma_to_if_arrow (e1 e2:nnrc) (v:var) :
    tnnrc_rewrites_to
      (NNRCUnop OpFlatten
               (NNRCFor v (NNRCUnop OpBag e2)
                       (NNRCIf e1
                              (NNRCUnop OpBag (NNRCVar v))
                              (NNRCConst (dcoll nil)))))
      (NNRCLet v e2 (NNRCIf e1 (NNRCUnop OpBag (NNRCVar v)) (NNRCConst (dcoll nil)))).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - rewrite sigma_to_if; reflexivity.
    - intros.
      nnrc_inverter.
      repeat (econstructor; eauto 2).
      simpl.
      nnrc_inverter.
      trivial.
  Qed.

  Ltac caselift_map H := match type of H with
      | context [lift_map ?x ?l] =>
        let fr := fresh "eqq" in
        case_eq (lift_map x l); [intros ? fr | intros fr];
          rewrite fr in H
             end; simpl in H.

  Lemma tcount_over_flat_for_either_if_nil_arrow v e1 xl e11 e12 xr ehead :
    tnnrc_rewrites_to
      (♯count(♯flatten(NNRCFor v
                              ehead (NNRCEither e1 xl
                                               (NNRCIf e11(‵{| e12|}) ‵{||}) xr ‵{||}))))
      (♯count(♯flatten(NNRCFor v
                              ehead (NNRCEither e1 xl
                                               (NNRCIf e11(‵{| ‵(dunit) |}) ‵{||}) xr ‵{||})))).
  Proof.
    red; intros.
    invcs H.
    invcs H5.
    invcs H2.
    invcs H3.
    rtype_equalizer.
    subst.
    invcs H6.
    apply Coll_right_inv in H4.
    subst.
    invcs H5.
    invcs H9.
    split.
    - econstructor; [econstructor| ].
      econstructor; [econstructor | ].
      econstructor; eauto 2.
      econstructor.
      + eauto.
      + econstructor.
        * eauto.
        * repeat (econstructor; simpl). 
        * repeat (econstructor; simpl). 
      + repeat (econstructor; simpl). 
    - intros; simpl.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ H H0 H2) as [?[eqq1 typ1]].
      unfold nnrc_eval in *;
      unfold nnrc_type in *; simpl in *;
      rewrite eqq1; simpl.
      destruct x; simpl; trivial.
      clear eqq1 ehead H2.
      induction l; simpl; trivial.
      inversion typ1; clear typ1; rtype_equalizer. 
      subst.
      inversion H3; clear H3; subst.
      assert (typ1':dcoll l ▹ Coll τ₁)
        by (econstructor; trivial).
      specialize (IHl typ1').
      caselift_map IHl; [ caselift_map IHl | ].
      + simpl.
        assert (bt2:bindings_type ((v, a) :: env) ((v, τ₁) :: τenv))
          by (econstructor; eauto).
        destruct (typed_nnrc_yields_typed_data _ _ _ _ H bt2 H8) as [?[eqq2 typ2]].
        unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
        rewrite eqq2.
        invcs H7.
        invcs H6.
        rtype_equalizer.
        subst.
        invcs typ2; rtype_equalizer.
        * subst.
          assert (tb12:bindings_type ((xl,d)::(v,a)::env) ((xl,τl)::(v,τ₁)::τenv))
            by (econstructor; eauto).
          destruct (typed_nnrc_yields_typed_data _ _ _ _ H tb12 H4) as [?[eqq12 typ12]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq12; simpl.
          dtype_inverter.
          destruct (typed_nnrc_yields_typed_data _ _ _ _ H tb12 H13) as [?[eqq3 typ3]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq3.
          simpl.
          { case_eq (oflatten l0);
            [intros ? reqq0 | intros reqq0];
            rewrite reqq0 in IHl;
            (case_eq (oflatten l1);
             [intros ? reqq1 | intros reqq1];
             rewrite reqq1 in IHl); simpl in IHl; inversion IHl.
            - apply of_nat_inv in H2.
              destruct x0; simpl;
              rewrite (oflatten_cons _ _ _ reqq0);
                rewrite (oflatten_cons _ _ _ reqq1); simpl;
              congruence.
            - destruct x0; simpl;
              rewrite (oflatten_cons_none _ _ reqq0);
                rewrite (oflatten_cons_none _ _ reqq1); simpl; trivial.
          }
        * subst.
          { case_eq (oflatten l0);
            [intros ? reqq0 | intros reqq0];
            rewrite reqq0 in IHl;
            (case_eq (oflatten l1);
             [intros ? reqq1 | intros reqq1];
             rewrite reqq1 in IHl); simpl in IHl; inversion IHl;
            simpl.
            - apply of_nat_inv in H2.
              rewrite (oflatten_cons _ _ _ reqq0);
                rewrite (oflatten_cons _ _ _ reqq1); simpl;
                  congruence.
            - rewrite (oflatten_cons_none _ _ reqq0);
                rewrite (oflatten_cons_none _ _ reqq1); simpl; trivial.
          }
      + cut False; [intuition | ].
        clear eqq IHl.
        induction l; simpl in eqq0; try discriminate.
        inversion typ1'; clear typ1'; rtype_equalizer. 
        subst.
        inversion H3; clear H3; subst.
        assert (typ1':dcoll l ▹ Coll τ₁)
          by (econstructor; trivial).
        clear H10.
        apply (IHl H12 typ1'); clear IHl.
        assert (tb:bindings_type ((v,a0)::env) ((v,τ₁)::τenv))
        by (econstructor; eauto).
        destruct (typed_nnrc_yields_typed_data _ _ _ _ H tb H8) as [?[eqq1 typ1]].
        unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
        rewrite eqq1 in eqq0; simpl in eqq0.
        destruct x; inversion typ1; rtype_equalizer.
        * subst.
          assert (tb2:bindings_type ((xl,x)::(v,a0)::env) ((xl,τl)::(v,τ₁)::τenv))
                 by (econstructor; eauto).
          destruct (typed_nnrc_yields_typed_data _ _ _ _ H tb2 H4) as [?[eqq2 typ2]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq2 in eqq0; simpl in eqq0.
          dtype_inverter.
          destruct x1; simpl in eqq0;
            apply none_lift in eqq0; trivial.
        * subst.
          apply none_lift in eqq0; trivial.
      + cut False; [intuition | ].
        clear IHl.
        induction l; simpl in eqq; try discriminate.
        inversion typ1'; clear typ1'; rtype_equalizer. 
        subst.
        inversion H3; clear H3; subst.
        assert (typ1':dcoll l ▹ Coll τ₁)
          by (econstructor; trivial).
        clear H9.
        apply (IHl H12 typ1'); clear IHl.
        assert (tb:bindings_type ((v,a0)::env) ((v,τ₁)::τenv))
        by (econstructor; eauto).
        destruct (typed_nnrc_yields_typed_data _ _ _ _ H tb H8) as [?[eqq1 typ1]].
        unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
        rewrite eqq1 in eqq; simpl in eqq.
        destruct x; inversion typ1; rtype_equalizer.
        * subst.
          assert (tb2:bindings_type ((xl,x)::(v,a0)::env) ((xl,τl)::(v,τ₁)::τenv))
                 by (econstructor; eauto).
          destruct (typed_nnrc_yields_typed_data _ _ _ _ H tb2 H4) as [?[eqq2 typ2]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq2 in eqq; simpl in eqq.
          dtype_inverter.
          invcs H6.
          invcs H10.
          rtype_equalizer.
          subst.
          destruct (typed_nnrc_yields_typed_data _ _ _ _ H tb2 H15) as [?[eqq3 typ3]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq3 in eqq.
          destruct x1; simpl in eqq;
          apply none_lift in eqq; trivial.
        * subst.
          apply none_lift in eqq; trivial.
  Qed.
    
  Lemma tcount_over_flat_for_either_either_nil_arrow v e1 xl e11 xll e12 xrr xr ehead :
      tnnrc_rewrites_to
        (♯count(♯flatten(NNRCFor v
                                ehead (NNRCEither e1 xl
                                           (NNRCEither e11 xll (‵{| e12|}) xrr ‵{||}) xr ‵{||}))))
        (♯count(♯flatten(NNRCFor v
                                ehead (NNRCEither e1 xl
                                           (NNRCEither e11 xll (‵{| ‵(dunit) |}) xrr ‵{||}) xr ‵{||})))).
  Proof.
    red; intros.
    invcs H.
    invcs H5.
    invcs H2.
    invcs H3.
    rtype_equalizer.
    subst.
    invcs H6.
    apply Coll_right_inv in H4.
    subst.
    invcs H5.
    invcs H9.
    split.
    - econstructor; [econstructor| ].
      econstructor; [econstructor | ].
      econstructor; eauto 2.
      econstructor.
      + eauto.
      + econstructor.
        * eauto.
        * repeat (econstructor; simpl). 
        * repeat (econstructor; simpl). 
      + repeat (econstructor; simpl). 
    - intros ? ? Hcenv; intros; simpl.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv H H2) as [?[eqq1 typ1]].
      unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
      rewrite eqq1; simpl.
      destruct x; simpl; trivial.
      clear eqq1 ehead H2.
      induction l; simpl; trivial.
      inversion typ1; clear typ1; rtype_equalizer. 
      subst.
      inversion H2; clear H2; subst.
      assert (typ1':dcoll l ▹ Coll τ₁)
        by (econstructor; trivial).
      clear H4.
      specialize (IHl typ1').
      caselift_map IHl; [ caselift_map IHl | ].
      + simpl.
        assert (bt2:bindings_type ((v, a) :: env) ((v, τ₁) :: τenv))
               by (econstructor; eauto).
        destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv bt2 H8) as [?[eqq2 typ2]].
        unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
        rewrite eqq2.
        invcs H11.
        invcs H4.
        rtype_equalizer.
        subst.
        invcs typ2; rtype_equalizer.
        * subst.
          assert (tb12:bindings_type ((xl,d)::(v,a)::env) ((xl,τl)::(v,τ₁)::τenv))
            by (econstructor; eauto).
          destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv tb12 H7) as [?[eqq12 typ12]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq12; simpl.
          { invcs typ12; rtype_equalizer.
            * subst.
              assert (tb122:bindings_type ((xll,d0)::(xl,d)::(v,a)::env) ((xll,τl0)::(xl,τl)::(v,τ₁)::τenv))
            by (econstructor; eauto).
          destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv tb122 H6) as [?[eqq3 typ3]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq3.
          simpl.
          { case_eq (oflatten l0);
            [intros ? reqq0 | intros reqq0];
            rewrite reqq0 in IHl;
            (case_eq (oflatten l1);
             [intros ? reqq1 | intros reqq1];
             rewrite reqq1 in IHl); simpl in IHl; inversion IHl.
            - apply of_nat_inv in H1.
              rewrite (oflatten_cons _ _ _ reqq0);
                rewrite (oflatten_cons _ _ _ reqq1); simpl;
              congruence.
            - rewrite (oflatten_cons_none _ _ reqq0);
                rewrite (oflatten_cons_none _ _ reqq1); simpl; trivial.
          }
        * subst.
          { case_eq (oflatten l0);
            [intros ? reqq0 | intros reqq0];
            rewrite reqq0 in IHl;
            (case_eq (oflatten l1);
             [intros ? reqq1 | intros reqq1];
             rewrite reqq1 in IHl); simpl in IHl; inversion IHl;
            simpl.
            - apply of_nat_inv in H1.
              rewrite (oflatten_cons _ _ _ reqq0);
                rewrite (oflatten_cons _ _ _ reqq1); simpl;
                  congruence.
            - rewrite (oflatten_cons_none _ _ reqq0);
                rewrite (oflatten_cons_none _ _ reqq1); simpl; trivial.
          }
          }
        * subst.
          { case_eq (oflatten l0);
            [intros ? reqq0 | intros reqq0];
            rewrite reqq0 in IHl;
            (case_eq (oflatten l1);
             [intros ? reqq1 | intros reqq1];
             rewrite reqq1 in IHl); simpl in IHl; inversion IHl; simpl.
            - apply of_nat_inv in H1.
              rewrite (oflatten_cons _ _ _ reqq0);
                rewrite (oflatten_cons _ _ _ reqq1); simpl;
              congruence.
            - rewrite (oflatten_cons_none _ _ reqq0);
                rewrite (oflatten_cons_none _ _ reqq1); simpl; trivial.
          }
      + cut False; [intuition | ].
        clear eqq IHl.
        induction l; simpl in eqq0; try discriminate.
        inversion typ1'; clear typ1'; rtype_equalizer. 
        subst.
        inversion H2; clear H2; subst.
        assert (typ1':dcoll l ▹ Coll τ₁)
          by (econstructor; trivial).
        clear H5.
        apply (IHl typ1'); clear IHl.
        assert (tb:bindings_type ((v,a0)::env) ((v,τ₁)::τenv))
        by (econstructor; eauto).
        destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv tb H8) as [?[eqq1 typ1]].
        unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
        rewrite eqq1 in eqq0; simpl in eqq0.
        destruct x; invcs typ1; rtype_equalizer.
        * subst.
          assert (tb2:bindings_type ((xl,x)::(v,a0)::env) ((xl,τl)::(v,τ₁)::τenv))
                 by (econstructor; eauto).
          destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv tb2 H7) as [?[eqq2 typ2]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq2 in eqq0; simpl in eqq0.
          { invcs typ2; rtype_equalizer.
            * subst; simpl in eqq0.
              unfold lift in eqq0.
              match_destr_in eqq0.
            * subst; simpl in eqq0.
              unfold lift in eqq0.
              match_destr_in eqq0.
          }
        * subst.
          unfold lift in eqq0.
          match_destr_in eqq0.
      + cut False; [intuition | ].
        clear IHl.
        induction l; simpl in eqq; try discriminate.
        inversion typ1'; clear typ1'; rtype_equalizer. 
        subst.
        inversion H2; clear H2; subst.
        assert (typ1':dcoll l ▹ Coll τ₁)
          by (econstructor; trivial).
        clear H5.
        apply (IHl typ1'); clear IHl.
        assert (tb:bindings_type ((v,a0)::env) ((v,τ₁)::τenv))
        by (econstructor; eauto).
        destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv tb H8) as [?[eqq1 typ1]].
        unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
        rewrite eqq1 in eqq; simpl in eqq.
        destruct x; inversion typ1; rtype_equalizer.
        * subst.
          assert (tb2:bindings_type ((xl,x)::(v,a0)::env) ((xl,τl)::(v,τ₁)::τenv))
                 by (econstructor; eauto).
          destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv tb2 H7) as [?[eqq2 typ2]].
          unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
          rewrite eqq2 in eqq; simpl in eqq.
          { invcs typ2; rtype_equalizer.
            * subst.
              invcs H11.
              invcs H9.
              rtype_equalizer.
              subst.
              assert (tb12:bindings_type ((xll,d)::(xl,x)::(v,a0)::env) ((xll,τl0)::(xl,τl)::(v,τ₁)::τenv))
                 by (econstructor; eauto).
              destruct (typed_nnrc_yields_typed_data _ _ _ _ Hcenv tb12 H14) as [?[eqq12 typ12]].
              unfold nnrc_eval in *; unfold nnrc_type in *; simpl in *.
              rewrite eqq12 in eqq.
              simpl in eqq.
              unfold lift in eqq.
              match_destr_in eqq.
            * subst; simpl in eqq.
              unfold lift in eqq.
              match_destr_in eqq.
          }
        * subst.
          unfold lift in eqq.
          match_destr_in eqq.
  Qed.

  (****************
   * OpRecProject *
   ****************)
  
  Lemma tnnrcproject_nil p :
    π[nil](p) ⇒ᶜ  ‵[||].
  Proof.
    red; simpl; intros.
    nnrc_inverter.
    split.
    - econstructor. apply dtrec_full.
      simpl. rewrite rproject_nil_r; trivial.
    - intros.
      unfold nnrc_eval in *; unfold nnrc_type in *.
      nnrc_inverter.
      nnrc_core_input_well_typed.
      dtype_inverter.
      rewrite rproject_nil_r.
      trivial.
  Qed.
  
  Lemma tnnrcproject_over_concat_rec_r_in sl s p₁ p₂ :
    In s sl ->
    π[sl](p₁ ⊕ ‵[| (s, p₂) |]) ⇒ᶜ π[remove string_dec s sl](p₁) ⊕ ‵[| (s, p₂) |] .
  Proof.
    red; simpl; intros.
    nnrc_inverter.
    split.
    - econstructor.
      3: econstructor; [| eauto]; eauto 2; econstructor.
      2: econstructor; [|eauto]; econstructor.
      + econstructor.
        unfold rec_concat_sort.
        rewrite rproject_rec_sort_commute, rproject_app.
        rewrite <- (rec_sort_rproject_remove_in s) by (simpl; intuition).
        simpl.
        destruct (in_dec string_dec s sl); [ | intuition ].
        trivial.
    + apply (sublist_remove equiv_dec s) in H1.
      rewrite remove_domain_filter in H1.
      unfold rec_concat_sort in H1.
      rewrite rec_sort_filter_fst_commute in H1 by (simpl; intuition).
      rewrite filter_app in H1; simpl in H1.
      unfold nequiv_decb, equiv_decb in H1.
      destruct (equiv_dec s s); [| congruence].
      simpl in H1.
      rewrite app_nil_r in H1.
      rewrite sort_sorted_is_id in H1.
      * rewrite H1.
        apply sublist_domain.
        apply filter_sublist.
      * apply sorted_over_filter; trivial.
    - intros.
      unfold nnrc_eval in *; unfold nnrc_type in *.
      nnrc_inverter.
      nnrc_core_input_well_typed.
      destruct dout; simpl; trivial.
      rewrite rproject_rec_sort_commute, rproject_app.
      rewrite <- (rec_sort_rproject_remove_in s) by (simpl; intuition).
      simpl.
      destruct (in_dec string_dec s sl); simpl; intuition.
      Unshelve.
      { simpl; trivial. }
      { eapply is_list_sorted_sublist.
         - eapply pf0.
         - apply sublist_domain.
           apply sublist_rproject.
      }
  Qed.

   Lemma tnnrcproject_over_const sl l :
    π[sl](NNRCConst (drec l)) ⇒ᶜ NNRCConst (drec (rproject l sl)).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcproject_over_const.
    - intros.
      nnrc_inverter.
      inversion H1; subst.
      rtype_equalizer. subst.
      econstructor.
      simpl.
      apply dtrec_full.
      rewrite <- rproject_map_fst_same; simpl; trivial.
      rewrite <- rproject_rec_sort_commute.
      eapply rproject_well_typed; try eassumption.
  Qed.

  Lemma tnnrcproject_over_rec_in sl s p :
    In s sl ->
    π[sl](‵[| (s, p) |]) ⇒ᶜ ‵[| (s, p) |].
  Proof.
    intros.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcproject_over_rec_in; trivial.
    - intros.
      nnrc_inverter.
      econstructor; eauto.
      destruct (@in_dec string string_dec
              s sl); [| intuition].
      econstructor.
  Qed.

  Lemma tnnrcproject_over_rec_nin sl s p :
    ~ In s sl ->
    π[sl](‵[| (s, p) |]) ⇒ᶜ ‵[||].
  Proof.
    red; simpl; intros.
    nnrc_inverter.
    split.
    - econstructor; eauto 2.
      econstructor; eauto 2.
      + reflexivity.
      + destruct (@in_dec string string_dec s sl); [intuition | ].
        simpl.
        econstructor; eauto.
    - intros.
      unfold nnrc_eval in *; unfold nnrc_type in *.
      nnrc_inverter.
      nnrc_core_input_well_typed.
      destruct (@in_dec string string_dec
                        s sl); intuition.
  Qed.

  Lemma tnnrcproject_over_concat_rec_r_nin sl s p₁ p₂ :
    ~ In s sl ->
    π[sl](p₁ ⊕ ‵[| (s, p₂) |]) ⇒ᶜ π[sl](p₁).
  Proof.
    red; simpl; intros.
    nnrc_inverter.
    split.
    - econstructor; [ | eauto].
      revert pf2.
      unfold rec_concat_sort.
      rewrite rproject_rec_sort_commute, rproject_app.
      simpl.
      destruct (in_dec string_dec s sl); [intuition | ].
      rewrite app_nil_r.
      rewrite sort_sorted_is_id.
      + intros. econstructor.
        apply (sublist_nin_remove equiv_dec _ _ _ n) in H1.
        rewrite remove_domain_filter in H1.
        unfold rec_concat_sort in H1.
        rewrite rec_sort_filter_fst_commute in H1 by (simpl; intuition).
        rewrite filter_app in H1; simpl in H1.
        unfold nequiv_decb, equiv_decb in H1.
        destruct (equiv_dec s s); [| congruence].
        simpl in H1.
        rewrite app_nil_r in H1.
        rewrite sort_sorted_is_id in H1.
        * rewrite H1.
          apply sublist_domain.
          apply filter_sublist.
        * apply sorted_over_filter; trivial.
      + apply sorted_over_filter; trivial.
    - intros.
      unfold nnrc_eval in *; unfold nnrc_type in *.
      nnrc_inverter.
      nnrc_core_input_well_typed.
      destruct dout; simpl; trivial.
      rewrite rproject_rec_sort_commute, rproject_app.
      simpl.
      destruct (in_dec string_dec s sl); simpl; [intuition | ].
      rewrite app_nil_r.
      rewrite sort_sorted_is_id; trivial.
      apply sorted_over_filter; trivial.
      apply data_type_normalized in τout.
      inversion τout; trivial.
  Qed.

  Lemma tnnrcproject_over_concat_rec_l_nin sl s p₁ p₂ :
    ~ In s sl ->
    π[sl](‵[| (s, p₁) |] ⊕ p₂) ⇒ᶜ π[sl](p₂).
  Proof.
    red; intros.
    nnrc_inverter.
    split.
    - econstructor; [ | eauto].
      revert pf2.
      unfold rec_concat_sort.
      rewrite rproject_rec_sort_commute, rproject_app.
      simpl.
      destruct (in_dec string_dec s sl); [intuition | ].
      simpl.
      rewrite sort_sorted_is_id.
      + intros. econstructor.
        apply (sublist_nin_remove equiv_dec _ _ _ n) in H1.
        rewrite remove_domain_filter in H1.
        unfold rec_concat_sort in H1.
        rewrite rec_sort_filter_fst_commute in H1 by (simpl; intuition).
        rewrite filter_app in H1; simpl in H1.
        unfold nequiv_decb, equiv_decb in H1.
        destruct (equiv_dec s s); [| congruence].
        simpl in H1.
        rewrite sort_sorted_is_id in H1.
        * rewrite H1.
          apply sublist_domain.
          apply filter_sublist.
        * apply sorted_over_filter; trivial.
      + apply sorted_over_filter; trivial.
    - intros.
      unfold nnrc_eval in *; unfold nnrc_type in *.
      nnrc_inverter.
      nnrc_core_input_well_typed.
      destruct dout0; trivial.
      simpl.
      replace (insertion_sort_insert rec_field_lt_dec (s, dout) (rec_sort l)) with
      (rec_sort ((s,dout)::l)) by reflexivity.
      rewrite rproject_rec_sort_commute.
      simpl.
      destruct (in_dec string_dec s sl); simpl; [intuition | ].
      rewrite sort_sorted_is_id; trivial.
      apply sorted_over_filter; trivial.
      apply data_type_normalized in τout0.
      inversion τout0; trivial.
  Qed.

  Lemma tnnrcproject_over_concat_recs_in_in sl s₁ p₁ s₂ p₂ :
    In s₁ sl -> In s₂ sl ->
    π[sl](‵[| (s₁, p₁) |] ⊕ ‵[| (s₂, p₂) |]) ⇒ᶜ ‵[| (s₁, p₁) |] ⊕ ‵[| (s₂, p₂) |].
  Proof.
    intros.
    apply nnrc_rewrites_typed_with_untyped.
    - rewrite nnrcproject_over_concat.
      repeat rewrite nnrcproject_over_rec_in by trivial.
      reflexivity.
    - intros.
      nnrc_inverter.
      econstructor; eauto 2.
      2: repeat (econstructor; eauto 2).
      2: repeat (econstructor; eauto 2).
      econstructor; eauto.
      unfold rec_concat_sort.
      rewrite rproject_rec_sort_commute, rproject_app.
      simpl.
      destruct (in_dec string_dec s sl); [| intuition ].
      destruct (in_dec string_dec s1 sl); [| intuition ].
      reflexivity.
      Unshelve.
      solve[eauto].
      solve[eauto].
  Qed.
  
  Lemma tnnrcproject_over_nnrcproject sl1 sl2 p :
    π[sl1](π[sl2](p)) ⇒ᶜ π[set_inter string_dec sl2 sl1](p).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcproject_over_nnrcproject.
    - intros.
      nnrc_inverter.
      generalize pf3.
      rewrite (rproject_rproject τ sl1 sl2).
      econstructor; eauto.
      econstructor.
      apply sublist_set_inter.
      trivial.
  Qed.

  Lemma tnnrcproject_over_either sl p xl p1 xr p2 :
    π[sl](NNRCEither p xl p1 xr p2) ⇒ᶜ NNRCEither p xl (π[sl](p1)) xr (π[sl](p2)).
  Proof.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcproject_over_either.
    - intros.
      nnrc_inverter.
      repeat (econstructor; eauto 2).
  Qed.

  (* { e₃ | $v₂ ∈ { e₂ | $v₁ ∈ e₁ } } ≡ { let $v₂ := e₂ in e₃ | $v₁ ∈ e₁ } *)
  Lemma tnnrcloop_fusion (v1 v2: var) (e1 e2 e3: nnrc) :
    ~ In v1 (nnrc_free_vars e3) ->
    tnnrc_rewrites_to
      (NNRCFor v2 (NNRCFor v1 e1 e2) e3)
      (NNRCFor v1 e1
               (NNRCLet v2 e2 e3)).
  Proof.
    intros.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrcloop_fusion; assumption.
    - intros.
      nnrc_inverter.
      fold nnrc_to_nnrc_base in *.
      repeat (econstructor; eauto 2).
      rewrite (@nnrc_type_remove_free_env _ τcenv ((v2, τ₁)::nil) v1 τ₁0 τenv e3 τ₂ H);
        trivial.
  Qed.
    
  (** Pushing a test into the tree of its condition keeps the type. *)
  Lemma nnrc_if_tree_push_type τcenv t a b :
    (forall v, In v (nnrc_if_tree_binders t) ->
               ~ In v (nnrc_free_vars a) /\ ~ In v (nnrc_free_vars b)) ->
    forall τenv τ,
      nnrc_type τcenv τenv (NNRCIf t a b) τ ->
      nnrc_type τcenv τenv (nnrc_if_tree_push t a b) τ.
  Proof.
    assert (Hadd: forall x t τenv e τ,
               ~ In x (nnrc_free_vars e) ->
               nnrc_type τcenv τenv e τ ->
               nnrc_type τcenv ((x,t)::τenv) e τ).
    { intros x t0 τenv e τ nin Ht.
      apply (@nnrc_type_remove_free_env _ τcenv nil x t0 τenv e τ nin); exact Ht. }
    unfold nnrc_type in *.
    induction t; intros Hfresh τenv τ Ht; try exact Ht.
    - destruct d; try exact Ht.
      destruct b0; simpl in *; inversion Ht; subst; assumption.
    - (* let *)
      simpl in *; inversion Ht; subst.
      match goal with
      | H : nnrc_core_type _ _ (NNRCLet _ _ _) _ |- _ => inversion H; subst
      end.
      destruct (Hfresh v (or_introl eq_refl)) as [nina ninb].
      econstructor; [eassumption| ].
      apply IHt2.
      + intros; apply Hfresh; auto.
      + simpl; constructor; [assumption| | ]; apply Hadd; assumption.
    - (* if *)
      simpl in *; inversion Ht; subst.
      match goal with
      | H : nnrc_core_type _ _ (NNRCIf _ _ _) _ |- _ => inversion H; subst
      end.
      constructor; [assumption| | ].
      + apply IHt2.
        * intros; apply Hfresh; apply in_or_app; auto.
        * simpl; constructor; assumption.
      + apply IHt3.
        * intros; apply Hfresh; apply in_or_app; auto.
        * simpl; constructor; assumption.
    - (* either *)
      simpl in *; inversion Ht; subst.
      match goal with
      | H : nnrc_core_type _ _ (NNRCEither _ _ _ _ _) _ |- _ => inversion H; subst
      end.
      destruct (Hfresh v (or_introl eq_refl)) as [ninal ninbl].
      destruct (Hfresh v0 (or_intror (or_introl eq_refl))) as [ninar ninbr].
      econstructor; [eassumption| | ].
      + apply IHt2.
        * intros; apply Hfresh; right; right; apply in_or_app; auto.
        * simpl; constructor; [assumption| | ]; apply Hadd; assumption.
      + apply IHt3.
        * intros; apply Hfresh; right; right; apply in_or_app; auto.
        * simpl; constructor; [assumption| | ]; apply Hadd; assumption.
  Qed.

  Lemma tnnrc_if_tree_push_arrow t a b :
    (forall v, In v (nnrc_if_tree_binders t) ->
               ~ In v (nnrc_free_vars a) /\ ~ In v (nnrc_free_vars b)) ->
    tnnrc_rewrites_to (NNRCIf t a b) (nnrc_if_tree_push t a b).
  Proof.
    intros Hfresh.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrc_if_tree_push_eq; trivial.
    - intros τcenv τenv τout Ht.
      apply nnrc_if_tree_push_type; trivial.
  Qed.

  (** ** Splitting a let-bound record into one let per field
      (typed version of [let_rec_fields_split]) *)

  Lemma let_rec_fields_type_remove τcenv (l1 news env:tbindings) e τ :
    (forall v, In v (domain news) -> ~ In v (nnrc_free_vars e)) ->
    nnrc_type τcenv (l1 ++ news ++ env) e τ <-> nnrc_type τcenv (l1 ++ env) e τ.
  Proof.
    induction news as [|[v t] news IH]; intros H; [ reflexivity | ].
    simpl app.
    rewrite (@nnrc_type_remove_free_env _ τcenv l1 v t).
    - apply IH; intros; apply H; simpl; auto.
    - apply H; simpl; auto.
  Qed.

  (** A tree of record constructions has a record type, in which each field
      has the type of its leaf. *)
  Lemma nnrc_rec_tree_type τcenv τenv t fields τ :
    nnrc_rec_tree_fields t = Some fields ->
    nnrc_type τcenv τenv t τ ->
    exists ts k rl pf,
      τ = Rec k rl pf
      /\ Forall2 (nnrc_type τcenv τenv) (map snd fields) ts
      /\ forall f, assoc_lookupr ODT_eqdec rl f
                   = assoc_lookupr ODT_eqdec (combine (map fst fields) ts) f.
  Proof.
    revert fields τ; induction t; intros fields τ H Ht; simpl in H; try discriminate.
    - destruct b; try discriminate.
      destruct (nnrc_rec_tree_fields t1) as [l1| ]; [ | discriminate ].
      destruct (nnrc_rec_tree_fields t2) as [l2| ]; [ | discriminate ].
      inversion H; subst; clear H.
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with
      | B : binary_op_type OpRecConcat _ _ _ |- _ => inversion B; subst
      end.
      match goal with
      | A : nnrc_core_type _ _ (nnrc_to_nnrc_base t1) _ |- _ =>
        destruct (IHt1 _ _ eq_refl A) as [ts1 [k1 [r1 [p1 [E1 [F1 L1]]]]]]
      end.
      match goal with
      | A : nnrc_core_type _ _ (nnrc_to_nnrc_base t2) _ |- _ =>
        destruct (IHt2 _ _ eq_refl A) as [ts2 [k2 [r2 [p2 [E2 [F2 L2]]]]]]
      end.
      apply Rec_inv in E1; destruct E1 as [? ?]; subst.
      apply Rec_inv in E2; destruct E2 as [? ?]; subst.
      exists (ts1 ++ ts2); do 3 eexists; split; [ reflexivity | ].
      split.
      + rewrite map_app; apply Forall2_app; trivial.
      + intros f.
        unfold rec_concat_sort.
        etransitivity; [ apply assoc_lookupr_drec_sort | ].
        rewrite map_app, let_rec_fields_combine_app
          by (rewrite length_map, <- (length_map snd); eapply Forall2_length; eauto).
        etransitivity; [ apply assoc_lookupr_app | ]; symmetry;
          etransitivity; [ apply assoc_lookupr_app | ]; rewrite L1, L2; reflexivity.
    - destruct u; try discriminate.
      inversion H; subst; clear H.
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with
      | B : unary_op_type (OpRec _) _ _ |- _ => inversion B; subst
      end.
      eexists (_ :: nil); do 3 eexists; split; [ reflexivity | ].
      split; [ | reflexivity ].
      simpl; constructor; [ eassumption | constructor ].
  Qed.

  Lemma let_rec_fields_lets_type τcenv vs es ts body τenv τ :
    length vs = length es ->
    (forall v e, In v vs -> In e es -> ~ In v (nnrc_free_vars e)) ->
    Forall2 (nnrc_type τcenv τenv) es ts ->
    nnrc_type τcenv (rev (combine vs ts) ++ τenv) body τ ->
    nnrc_type τcenv τenv (let_rec_fields_lets (combine vs es) body) τ.
  Proof.
    revert es ts τenv; induction vs as [|v vs IH]; intros [|e es] ts τenv L F Fa Ht;
      try discriminate.
    - inversion Fa; subst; exact Ht.
    - inversion Fa as [|? t ? ts' He Fa']; subst.
      unfold nnrc_type; simpl; econstructor; [ exact He | ].
      apply (IH es ts').
      + simpl in L; congruence.
      + intros; apply F; simpl; auto.
      + assert (G: forall e0, In e0 es -> ~ In v (nnrc_free_vars e0))
          by (intros; apply F; simpl; auto).
        clear - Fa' G.
        induction Fa' as [|e0 t0 es ts' H0 Fa' IH]; constructor.
        * apply (@nnrc_type_remove_free_env _ τcenv nil v t τenv e0 t0); trivial.
          apply G; simpl; auto.
        * apply IH; intros; apply G; simpl; auto.
      + simpl in Ht; rewrite <- app_assoc in Ht; exact Ht.
  Qed.

  (** The replacement keeps the type, when the new variables have the types of
      the fields of [x]. *)
  Lemma nnrc_dots_to_vars_type τcenv x names e e' news τenv k rl pf :
    ~ In x (map snd names) ->
    nnrc_dots_to_vars x names e = Some e' ->
    (forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e)) ->
    incl (domain news) (map snd names) ->
    lookup equiv_dec τenv x = Some (Rec k rl pf) ->
    (forall f v, assoc_lookupr string_dec names f = Some v ->
                 exists t, assoc_lookupr ODT_eqdec rl f = Some t
                           /\ lookup equiv_dec news v = Some t) ->
    forall l1 τ,
      ~ In x (domain l1) ->
      (forall v, In v (domain l1) -> ~ In v (map snd names)) ->
      nnrc_type τcenv (l1 ++ τenv) e τ ->
      nnrc_type τcenv (l1 ++ news ++ τenv) e' τ.
  Proof.
    intros Hx Hdots Hfree Hnews Hrec Hfields.
    assert (Hrem: forall l1 e0 τ,
               (forall v, In v (map snd names) -> ~ In v (nnrc_free_vars e0)) ->
               nnrc_type τcenv (l1 ++ τenv) e0 τ ->
               nnrc_type τcenv (l1 ++ news ++ τenv) e0 τ).
    { intros l1 e0 τ H Ht; apply let_rec_fields_type_remove; auto. }
    assert (Hbody: forall (y:var) t l1 b τ,
               (forall v, In v (map snd names) -> ~ In v (remove string_eqdec y (nnrc_free_vars b))) ->
               ~ In y (map snd names) ->
               nnrc_type τcenv ((y,t) :: l1 ++ τenv) b τ ->
               nnrc_type τcenv ((y,t) :: l1 ++ news ++ τenv) b τ).
    { intros y t l1 b τ H ny; apply (Hrem ((y,t)::l1)).
      intros v inv inb; apply (H v inv).
      apply remove_in_neq; trivial.
      intros ->; tauto. }
    revert e' Hdots Hfree.
    induction e; intros e' Hdots Hfree l1 τ Hl1x Hl1 Ht; simpl in Hdots, Hfree.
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
      unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor; [ eassumption | | ].
      + apply (IHe1 _ eq_refl F1); trivial.
      + apply (IHe2 _ eq_refl F2); trivial.
    - assert (Hrec': lift (NNRCUnop u) (nnrc_dots_to_vars x names e) = Some e' ->
                     nnrc_type τcenv (l1 ++ news ++ τenv) e' τ).
      { destruct (nnrc_dots_to_vars x names e) eqn:E1; simpl; [ | discriminate ].
        intros HH; inversion HH; subst.
        unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
        econstructor; [ eassumption | ].
        apply (IHe _ eq_refl Hfree); trivial. }
      destruct u; auto.
      destruct e; auto.
      destruct (string_dec v x).
      + subst v.
        destruct (assoc_lookupr string_dec names s) as [w| ] eqn:E; simpl in Hdots; [ | discriminate ].
        inversion Hdots; subst.
        destruct (Hfields _ _ E) as [t [Hr Hw]].
        unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
        match goal with
        | B : unary_op_type (OpDot _) _ _ |- _ => inversion B; subst
        end.
        match goal with
        | A : nnrc_core_type _ _ (NNRCVar x) _ |- _ => inversion A; subst
        end.
        match goal with
        | A : lookup equiv_dec (l1 ++ τenv) x = Some _ |- _ =>
          rewrite (let_rec_fields_lookup_app _ l1 τenv x Hl1x) in A;
            assert (EE: Some (Rec k rl pf) = Some (Rec k0 τ' pf0))
              by (etransitivity; [ symmetry; exact Hrec | exact A ])
        end.
        assert (EEr: Rec k rl pf = Rec k0 τ' pf0) by congruence.
        apply Rec_inv in EEr; destruct EEr; subst.
        assert (τ = t).
        { match goal with
          | A : tdot rl s = Some τ |- _ => unfold tdot, edot in A;
              assert (Some τ = Some t) by (etransitivity; [ symmetry; exact A | exact Hr ])
          end.
          congruence. }
        subst t.
        constructor.
        rewrite let_rec_fields_lookup_app.
        * apply let_rec_fields_lookup_app_some; exact Hw.
        * intros inn; apply (Hl1 w inn).
          apply assoc_lookupr_in in E.
          apply (in_map snd) in E; trivial.
      + inversion Hdots; subst; apply Hrem; trivial.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [ | discriminate ].
      assert (F1: forall w, In w (map snd names) -> ~ In w (nnrc_free_vars e1))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      assert (F2: forall w, In w (map snd names) -> ~ In w (remove string_eqdec v (nnrc_free_vars e2)))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      destruct (string_dec v x).
      + subst v; inversion Hdots; subst.
        unfold nnrc_type; simpl; econstructor.
        * apply (IHe1 _ eq_refl F1); eassumption.
        * apply (Hbody x); trivial.
      + destruct (in_dec string_dec v (map snd names)) as [|nv]; [ discriminate | ].
        destruct (nnrc_dots_to_vars x names e2) eqn:E2; [ | discriminate ].
        inversion Hdots; subst.
        unfold nnrc_type; simpl; econstructor.
        * apply (IHe1 _ eq_refl F1); eassumption.
        * apply (fun F H1 H2 H3 => IHe2 _ eq_refl F ((v,τ₁)::l1) τ H1 H2 H3).
          -- intros w inw inn; apply (F2 w inw).
             apply remove_in_neq; trivial.
             intros ->; tauto.
          -- simpl; intros [?|?]; [ congruence | tauto ].
          -- simpl; intros w [<-|inw]; auto.
          -- assumption.
    - destruct (nnrc_dots_to_vars x names e1) eqn:E1; [ | discriminate ].
      assert (F1: forall w, In w (map snd names) -> ~ In w (nnrc_free_vars e1))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      assert (F2: forall w, In w (map snd names) -> ~ In w (remove string_eqdec v (nnrc_free_vars e2)))
        by (intros w inw inn; apply (Hfree w inw); apply in_app_iff; auto).
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      destruct (string_dec v x).
      + subst v; inversion Hdots; subst.
        unfold nnrc_type; simpl; econstructor.
        * apply (IHe1 _ eq_refl F1); eassumption.
        * apply (Hbody x); trivial.
      + destruct (in_dec string_dec v (map snd names)) as [|nv]; [ discriminate | ].
        destruct (nnrc_dots_to_vars x names e2) eqn:E2; [ | discriminate ].
        inversion Hdots; subst.
        unfold nnrc_type; simpl; econstructor.
        * apply (IHe1 _ eq_refl F1); eassumption.
        * apply (fun F H1 H2 H3 => IHe2 _ eq_refl F ((v,τ₁)::l1) τ₂ H1 H2 H3).
          -- intros w inw inn; apply (F2 w inw).
             apply remove_in_neq; trivial.
             intros ->; tauto.
          -- simpl; intros [?|?]; [ congruence | tauto ].
          -- simpl; intros w [<-|inw]; auto.
          -- assumption.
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
      unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor.
      + apply (IHe1 _ eq_refl F1); trivial.
      + apply (IHe2 _ eq_refl F2); trivial.
      + apply (IHe3 _ eq_refl F3); trivial.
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
      unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor.
      + apply (IHe1 _ eq_refl F1); eassumption.
      + destruct (string_dec v x).
        * subst v; inversion El; subst; apply (Hbody x); trivial.
        * destruct (in_dec string_dec v (map snd names)) as [|nv]; [ discriminate | ].
          apply (fun F H1 H2 H3 => IHe2 _ El F ((v,τl)::l1) τ H1 H2 H3).
          -- intros w inw inn; apply (F2 w inw).
             apply remove_in_neq; trivial.
             intros ->; tauto.
          -- simpl; intros [?|?]; [ congruence | tauto ].
          -- simpl; intros w [<-|inw]; auto.
          -- assumption.
      + destruct (string_dec v0 x).
        * subst v0; inversion Er; subst; apply (Hbody x); trivial.
        * destruct (in_dec string_dec v0 (map snd names)) as [|nv]; [ discriminate | ].
          apply (fun F H1 H2 H3 => IHe3 _ Er F ((v0,τr)::l1) τ H1 H2 H3).
          -- intros w inw inn; apply (F3 w inw).
             apply remove_in_neq; trivial.
             intros ->; tauto.
          -- simpl; intros [?|?]; [ congruence | tauto ].
          -- simpl; intros w [<-|inw]; auto.
          -- assumption.
    - destruct (in_dec string_dec x (nnrc_free_vars e)); [ discriminate | ].
      inversion Hdots; subst; apply Hrem; trivial.
  Qed.

  Lemma tlet_rec_fields_split x t body fields vs body' avoid :
    nnrc_rec_tree_fields t = Some fields ->
    NoDup (map fst fields) ->
    length vs = length fields ->
    NoDup vs ->
    (forall v, In v vs -> ~ In v avoid) ->
    incl (x :: nnrc_free_vars body ++ nnrc_free_vars t) avoid ->
    nnrc_dots_to_vars x (combine (map fst fields) vs) body = Some body' ->
    tnnrc_rewrites_to (NNRCLet x t body)
                      (let_rec_fields_lets (combine vs (map snd fields)) body').
  Proof.
    intros Htr NDf L NDv Fv Hav Hdots.
    apply nnrc_rewrites_typed_with_untyped.
    - apply (let_rec_fields_split x t body fields vs body' avoid); trivial.
    - intros τcenv τenv τout Ht.
      assert (Lf: length vs = length (map fst fields)) by (rewrite length_map; trivial).
      assert (Hsnd: map snd (combine (map fst fields) vs) = vs)
        by (apply let_rec_fields_codomain_combine; trivial).
      assert (Hx: ~ In x vs).
      { intros inn; apply (Fv x inn); apply Hav; simpl; auto. }
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with
      | A : nnrc_core_type _ _ (nnrc_to_nnrc_base t) _ |- _ =>
        destruct (nnrc_rec_tree_type τcenv τenv t fields _ Htr A)
          as [ts [k [rl [pf [E [Fa Hr]]]]]]
      end.
      subst.
      assert (Lt: length ts = length (map fst fields)).
      { rewrite length_map, <- (length_map snd); symmetry; eapply Forall2_length; eauto. }
      apply (let_rec_fields_lets_type τcenv vs (map snd fields) ts).
      + rewrite length_map; trivial.
      + intros v e inv ine inf; apply (Fv v inv); apply Hav.
        simpl; right; apply in_app_iff; right.
        apply (nnrc_rec_tree_free_vars t fields Htr v e); trivial.
      + exact Fa.
      + set (news := rev (combine vs ts)).
        assert (Hnews: forall v, In v (domain news) -> In v vs)
          by (intros v; apply let_rec_fields_news_domain).
        apply (@nnrc_type_remove_free_env _ τcenv news x (Rec k rl pf) τenv body' τout).
        { apply (nnrc_dots_to_vars_not_free x (combine (map fst fields) vs) body); trivial.
          rewrite Hsnd; trivial. }
        apply (fun H1 H2 H3 H4 H5 H6 =>
                 nnrc_dots_to_vars_type τcenv x (combine (map fst fields) vs)
                                        body body' news ((x,Rec k rl pf)::τenv) k rl pf
                                        H1 Hdots H2 H3 H4 H5 nil τout H6).
        * rewrite Hsnd; trivial.
        * intros v; rewrite Hsnd; intros inv inb; apply (Fv v inv); apply Hav.
          simpl; right; apply in_app_iff; auto.
        * intros v; rewrite Hsnd; auto.
        * simpl; destruct (equiv_dec x x); [ reflexivity | congruence ].
        * intros f v Hf.
          destruct (let_rec_fields_env_lookup (map fst fields) vs ts f v ODT_eqdec)
            as [d [H1 H2]]; trivial.
          exists d; split; trivial.
          etransitivity; [ apply Hr | exact H1 ].
        * simpl; tauto.
        * simpl; tauto.
        * assumption.
  Qed.

  (** A binding of a variable that is not free in [e], or is bound again
      above it, keeps the type of [e]. *)
  Lemma either_tree_weaken_type τcenv y τy x τx τenv e τ :
    (In x (nnrc_free_vars e) -> x = y) ->
    nnrc_type τcenv ((y,τy)::τenv) e τ ->
    nnrc_type τcenv ((y,τy)::(x,τx)::τenv) e τ.
  Proof.
    intros Hx Ht.
    destruct (string_dec x y) as [->|neq].
    - apply (nnrc_type_remove_duplicate_env nil y τy nil τx τenv e τ); exact Ht.
    - apply (@nnrc_type_remove_free_env _ τcenv ((y,τy)::nil) x τx τenv e τ);
        [intros HI; apply neq; auto | exact Ht].
  Qed.

  (** [either_tree_push] keeps the type. *)
  Lemma either_tree_push_type τcenv t yl e1 yr e2 :
    (forall x, In x (either_tree_binders t) ->
               (In x (nnrc_free_vars e1) -> x = yl) /\ (In x (nnrc_free_vars e2) -> x = yr)) ->
    forall τenv τ,
      nnrc_type τcenv τenv (NNRCEither t yl e1 yr e2) τ ->
      nnrc_type τcenv τenv (either_tree_push t yl e1 yr e2) τ.
  Proof.
    induction t; intros Hb τenv τout Ht; try exact Ht.
    - (* constant *)
      destruct d; try exact Ht;
        unfold nnrc_type in *; simpl in *; inversion Ht; subst;
        match goal with H : nnrc_core_type _ _ (NNRCConst _) _ |- _ => inversion H; subst end;
        match goal with H : data_type _ _ |- _ =>
          destruct (data_type_Either_inv H) as [[? [Heq ?]]|[? [Heq ?]]];
            inversion Heq; subst end;
        econstructor; eauto 2; econstructor; eauto 2.
    - (* left, right *)
      destruct u; try exact Ht;
        nnrc_inverter;
        repeat (econstructor; eauto 2).
    - (* let *)
      simpl in Hb.
      unfold nnrc_type in Ht |- *; simpl in Ht |- *.
      inversion Ht; subst.
      match goal with H : nnrc_core_type _ _ (cNNRC.NNRCLet _ _ _) _ |- _ => inversion H; subst end.
      econstructor; [eassumption| ].
      destruct (Hb v (or_introl eq_refl)) as [B1 B2].
      apply IHt2; [intros; apply Hb; right; trivial| ].
      unfold nnrc_type; simpl.
      econstructor; [eassumption| | ].
      + apply either_tree_weaken_type; assumption.
      + apply either_tree_weaken_type; assumption.
    - (* if *)
      simpl in Hb.
      unfold nnrc_type in Ht |- *; simpl in Ht |- *.
      inversion Ht; subst.
      match goal with H : nnrc_core_type _ _ (cNNRC.NNRCIf _ _ _) _ |- _ => inversion H; subst end.
      econstructor; [eassumption| | ].
      + apply IHt2; [intros; apply Hb; apply in_or_app; left; trivial| ].
        unfold nnrc_type; simpl; econstructor; eassumption.
      + apply IHt3; [intros; apply Hb; apply in_or_app; right; trivial| ].
        unfold nnrc_type; simpl; econstructor; eassumption.
    - (* either *)
      simpl in Hb.
      unfold nnrc_type in Ht |- *; simpl in Ht |- *.
      inversion Ht; subst.
      match goal with H : nnrc_core_type _ _ (cNNRC.NNRCEither _ _ _ _ _) _ |- _ => inversion H; subst end.
      econstructor; [eassumption| | ].
      + destruct (Hb v (or_introl eq_refl)) as [B1 B2].
        apply IHt2; [intros; apply Hb; right; right; apply in_or_app; left; trivial| ].
        unfold nnrc_type; simpl.
        econstructor; [eassumption| | ].
        * apply either_tree_weaken_type; assumption.
        * apply either_tree_weaken_type; assumption.
      + destruct (Hb v0 (or_intror (or_introl eq_refl))) as [B1 B2].
        apply IHt3; [intros; apply Hb; right; right; apply in_or_app; right; trivial| ].
        unfold nnrc_type; simpl.
        econstructor; [eassumption| | ].
        * apply either_tree_weaken_type; assumption.
        * apply either_tree_weaken_type; assumption.
  Qed.

  Lemma teither_tree_push_arrow t yl e1 yr e2 :
    either_tree_captures (either_tree_binders t) yl e1 = false ->
    either_tree_captures (either_tree_binders t) yr e2 = false ->
    tnnrc_rewrites_to (NNRCEither t yl e1 yr e2) (either_tree_push t yl e1 yr e2).
  Proof.
    intros H1 H2.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrc_either_tree_push_eq; assumption.
    - intros τcenv τenv τout.
      apply either_tree_push_type.
      intros x Hx; split; intros Hfv.
      + apply (either_tree_captures_false _ _ _ H1); trivial.
      + apply (either_tree_captures_false _ _ _ H2); trivial.
  Qed.

  (** A variable that is not free in [e3], other than [x], can be bound
      under [x]. *)
  Lemma nnrc_for_tree_type_under τcenv x e3 τx τ3 v t τenv :
    ~ In v (remove string_dec x (nnrc_free_vars e3)) ->
    nnrc_type τcenv ((x,τx)::τenv) e3 τ3 ->
    nnrc_type τcenv ((x,τx)::(v,t)::τenv) e3 τ3.
  Proof.
    intros nin Ht.
    destruct (string_dec v x) as [e| n].
    - subst.
      apply (@nnrc_type_remove_duplicate_env _ τcenv nil x τx nil t τenv e3 τ3); exact Ht.
    - apply (@nnrc_type_remove_free_env _ τcenv ((x,τx)::nil) v t τenv e3 τ3).
      + intros inn; apply nin; apply in_in_remove; assumption.
      + exact Ht.
  Qed.

  (** Pushing a loop into the tree of a collection keeps the type. *)
  Lemma nnrc_for_tree_push_type τcenv x e3 τx τ3 b :
    (forall v, In v (nnrc_for_tree_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    forall τenv,
      nnrc_type τcenv τenv b (Coll τx) ->
      nnrc_type τcenv ((x,τx)::τenv) e3 τ3 ->
      nnrc_type τcenv τenv (nnrc_for_tree_push b x e3) (Coll τ3).
  Proof.
    pose proof (nnrc_for_tree_type_under τcenv x e3 τx τ3) as Hadd.
    unfold nnrc_type in *.
    pose (P := fun b : nnrc =>
                 (forall v, In v (nnrc_for_tree_binders b) ->
                            ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
                 forall τenv,
                   nnrc_core_type τcenv τenv (nnrc_to_nnrc_base b) (Coll τx) ->
                   nnrc_core_type τcenv ((x,τx)::τenv) (nnrc_to_nnrc_base e3) τ3 ->
                   nnrc_core_type τcenv τenv
                                  (nnrc_to_nnrc_base (nnrc_for_tree_push b x e3)) (Coll τ3)).
    (* the property of [b], and of its body when [b] is a loop *)
    assert (H: P b /\ match b with NNRCFor _ _ b' => P b' | _ => True end);
      [ | exact (proj1 H) ].
    induction b; (split; [ | try exact I ]);
      repeat match goal with H : _ /\ _ |- _ => destruct H end;
      try assumption; unfold P; intros Hfresh τenv Hb He3;
      try (simpl in *; econstructor; eassumption).
    - (* const *)
      destruct d; try (simpl in *; econstructor; eassumption).
      destruct l; try (simpl in *; econstructor; eassumption).
      simpl in *.
      nnrc_inverter.
      repeat (econstructor; simpl).
    - (* unop *)
      destruct u; try (simpl in *; econstructor; eassumption).
      + (* bag *)
        simpl in *.
        nnrc_inverter.
        repeat (econstructor; eauto).
      + (* flattened loop *)
        destruct b; try (simpl in *; econstructor; eassumption).
        simpl in *.
        nnrc_inverter.
        fold nnrc_to_nnrc_base in *.
        econstructor.
        * econstructor.
        * econstructor; [eassumption| ].
          apply H0.
          -- intros; apply Hfresh; right; trivial.
          -- assumption.
          -- apply Hadd; [apply Hfresh; left; trivial| assumption].
    - (* let *)
      simpl in *; inversion Hb; subst.
      econstructor; [eassumption| ].
      apply H.
      + intros; apply Hfresh; auto.
      + assumption.
      + apply Hadd; [apply Hfresh; auto| assumption].
    - (* if *)
      simpl in *; inversion Hb; subst.
      constructor; [assumption| | ].
      + apply H1; [intros; apply Hfresh; apply in_or_app; auto| assumption| assumption].
      + apply H; [intros; apply Hfresh; apply in_or_app; auto| assumption| assumption].
    - (* either *)
      simpl in *; inversion Hb; subst.
      econstructor; [eassumption| | ].
      + apply H1.
        * intros; apply Hfresh; right; right; apply in_or_app; auto.
        * assumption.
        * apply Hadd; [apply Hfresh; auto| assumption].
      + apply H.
        * intros; apply Hfresh; right; right; apply in_or_app; auto.
        * assumption.
        * apply Hadd; [apply Hfresh; right; auto| assumption].
  Qed.

  (** Typed version of [nnrc_for_tree_push_eq]. *)
  Lemma tnnrc_for_tree_push_arrow x y e1 b e3 :
    (forall v, In v (y :: nnrc_for_tree_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    tnnrc_rewrites_to
      (NNRCFor x (NNRCUnop OpFlatten (NNRCFor y e1 b)) e3)
      (NNRCUnop OpFlatten (NNRCFor y e1 (nnrc_for_tree_push b x e3))).
  Proof.
    intros Hfresh.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrc_for_tree_push_eq; trivial.
    - intros τcenv τenv τout Ht.
      unfold nnrc_type in Ht; simpl in Ht.
      nnrc_inverter.
      fold nnrc_to_nnrc_base in *.
      econstructor.
      + econstructor.
      + econstructor; [eassumption| ].
        apply nnrc_for_tree_push_type with (τx:=τ₁).
        * intros; apply Hfresh; right; trivial.
        * assumption.
        * apply (nnrc_for_tree_type_under τcenv x e3 τ₁ τ₂ y); [apply Hfresh; left; trivial| assumption].
  Qed.

  (** A variable that is not free in [e] other than as [x] can be added to the
      environment below the binding of [x]. *)
  Lemma nnrc_flatten_for_type_under τcenv τenv x τx v t e τ :
    ~ In v (remove string_dec x (nnrc_free_vars e)) ->
    nnrc_type τcenv ((x,τx)::τenv) e τ ->
    nnrc_type τcenv ((x,τx)::(v,t)::τenv) e τ.
  Proof.
    intros nin Ht.
    destruct (string_dec v x).
    - subst.
      apply (@nnrc_type_remove_duplicate_env _ τcenv nil x τx nil t τenv); exact Ht.
    - apply (@nnrc_type_remove_free_env _ τcenv ((x,τx)::nil) v t τenv); trivial.
      intros isin; apply nin; apply remove_in_neq; auto.
  Qed.

  (** Pushing a flattened loop into the tree of a collection keeps the type. *)
  Lemma nnrc_flatten_for_push_type τcenv x e3 τx τr b :
    (forall v, In v (flatten_for_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    forall τenv,
      nnrc_type τcenv ((x,τx)::τenv) e3 (Coll τr) ->
      nnrc_type τcenv τenv b (Coll τx) ->
      nnrc_type τcenv τenv (flatten_for_push b x e3) (Coll τr).
  Proof.
    assert (Hleaf: forall u τenv,
               nnrc_type τcenv ((x,τx)::τenv) e3 (Coll τr) ->
               nnrc_type τcenv τenv u (Coll τx) ->
               nnrc_type τcenv τenv (NNRCUnop OpFlatten (NNRCFor x u e3)) (Coll τr)).
    { intros u τenv He3 Hu.
      unfold nnrc_type in *; simpl in *.
      econstructor; [apply type_OpFlatten| ].
      econstructor; eassumption. }
    induction b; intros Hfresh τenv He3 Hb;
      try exact (Hleaf _ _ He3 Hb).
    - (* constant: the empty bag, or a leaf *)
      destruct d; try exact (Hleaf _ _ He3 Hb).
      destruct l; try exact (Hleaf _ _ He3 Hb).
      unfold nnrc_type in *; simpl in *; inversion Hb; subst.
      constructor.
      apply dtcoll; apply Forall_nil.
    - (* let *)
      unfold nnrc_type in Hb; simpl in Hb; inversion Hb; subst.
      unfold nnrc_type; simpl.
      econstructor; [eassumption| ].
      apply IHb2; trivial.
      + intros; apply Hfresh; simpl; auto.
      + apply nnrc_flatten_for_type_under; trivial; apply Hfresh; simpl; auto.
    - (* if *)
      unfold nnrc_type in Hb; simpl in Hb; inversion Hb; subst.
      unfold nnrc_type; simpl.
      constructor; [assumption| | ].
      + apply IHb2; trivial.
        intros; apply Hfresh; simpl; apply in_or_app; auto.
      + apply IHb3; trivial.
        intros; apply Hfresh; simpl; apply in_or_app; auto.
    - (* either *)
      unfold nnrc_type in Hb; simpl in Hb; inversion Hb; subst.
      unfold nnrc_type; simpl.
      econstructor; [eassumption| | ].
      + apply IHb2; trivial.
        * intros; apply Hfresh; simpl; right; right; apply in_or_app; auto.
        * apply nnrc_flatten_for_type_under; trivial; apply Hfresh; simpl; auto.
      + apply IHb3; trivial.
        * intros; apply Hfresh; simpl; right; right; apply in_or_app; auto.
        * apply nnrc_flatten_for_type_under; trivial; apply Hfresh; simpl; auto.
  Qed.

  (* ♯flatten({ e3 | x ∈ ♯flatten({ b | y ∈ e1 }) })
       ⇒ ♯flatten({ push b x e3 | y ∈ e1 }) *)
  Lemma tnnrc_flatten_for_flatten_arrow x y e1 b e3 :
    (forall v, In v (y :: flatten_for_binders b) ->
               ~ In v (remove string_dec x (nnrc_free_vars e3))) ->
    tnnrc_rewrites_to
      (NNRCUnop OpFlatten (NNRCFor x (NNRCUnop OpFlatten (NNRCFor y e1 b)) e3))
      (NNRCUnop OpFlatten (NNRCFor y e1 (flatten_for_push b x e3))).
  Proof.
    intros Hfresh.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrc_flatten_for_flatten; trivial.
    - intros τcenv τenv τout Ht.
      unfold nnrc_type in Ht; simpl in Ht.
      nnrc_core_inverter.
      unfold nnrc_type; simpl.
      econstructor; [apply type_OpFlatten| ].
      econstructor; [eassumption| ].
      eapply nnrc_flatten_for_push_type.
      + intros; apply Hfresh; simpl; auto.
      + apply nnrc_flatten_for_type_under; [apply Hfresh; simpl; auto| eassumption].
      + assumption.
  Qed.

  (** ** Reading the fields of a let-bound record at their source
      (typed version of [nnrc_let_rec_dots_law]) *)

  (** Bindings of variables that are not free in [e] do not change its type. *)
  Lemma tlet_rec_dots_type_remove τcenv (news env:tbindings) e τ :
    (forall v, In v (domain news) -> ~ In v (nnrc_free_vars e)) ->
    nnrc_type τcenv (news ++ env) e τ <-> nnrc_type τcenv env e τ.
  Proof.
    induction news as [|[v t] news IH]; intros H; [ reflexivity | ].
    simpl app.
    etransitivity.
    - apply (@nnrc_type_remove_free_env _ τcenv nil v t (news ++ env) e τ).
      apply H; simpl; auto.
    - apply IH; intros; apply H; simpl; auto.
  Qed.

  (** A tree of record constructions has a record type, in which each field
      has the type of its leaf. *)
  Lemma tlet_rec_dots_tree_type τcenv τenv t fields τ :
    nnrc_let_rec_dots_fields t = Some fields ->
    nnrc_type τcenv τenv t τ ->
    exists ts k rl pf,
      τ = Rec k rl pf
      /\ Forall2 (nnrc_type τcenv τenv) (map snd fields) ts
      /\ forall f, assoc_lookupr ODT_eqdec rl f
                   = assoc_lookupr ODT_eqdec (combine (map fst fields) ts) f.
  Proof.
    revert fields τ; induction t; intros fields τ H Ht; simpl in H; try discriminate.
    - destruct b; try discriminate.
      destruct (nnrc_let_rec_dots_fields t1) as [l1| ]; [ | discriminate ].
      destruct (nnrc_let_rec_dots_fields t2) as [l2| ]; [ | discriminate ].
      inversion H; subst; clear H.
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with
      | B : binary_op_type OpRecConcat _ _ _ |- _ => inversion B; subst
      end.
      match goal with
      | A : nnrc_core_type _ _ (nnrc_to_nnrc_base t1) _ |- _ =>
        destruct (IHt1 _ _ eq_refl A) as [ts1 [k1 [r1 [p1 [E1 [F1 L1]]]]]]
      end.
      match goal with
      | A : nnrc_core_type _ _ (nnrc_to_nnrc_base t2) _ |- _ =>
        destruct (IHt2 _ _ eq_refl A) as [ts2 [k2 [r2 [p2 [E2 [F2 L2]]]]]]
      end.
      apply Rec_inv in E1; destruct E1 as [? ?]; subst.
      apply Rec_inv in E2; destruct E2 as [? ?]; subst.
      exists (ts1 ++ ts2); do 3 eexists; split; [ reflexivity | ].
      split.
      + rewrite map_app; apply Forall2_app; trivial.
      + intros f.
        unfold rec_concat_sort.
        etransitivity; [ apply assoc_lookupr_drec_sort | ].
        rewrite map_app, let_rec_dots_combine_app
          by (rewrite length_map, <- (length_map snd); eapply Forall2_length; eauto).
        etransitivity; [ apply assoc_lookupr_app | ]; symmetry;
          etransitivity; [ apply assoc_lookupr_app | ]; rewrite L1, L2; reflexivity.
    - destruct u; try discriminate.
      inversion H; subst; clear H.
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with
      | B : unary_op_type (OpRec _) _ _ |- _ => inversion B; subst
      end.
      eexists (_ :: nil); do 3 eexists; split; [ reflexivity | ].
      split; [ | reflexivity ].
      simpl; constructor; [ eassumption | constructor ].
  Qed.

  (** A field of the list and the field of the same name in the types of the
      list hold matching expression and type. *)
  Lemma tlet_rec_dots_lookup_types {A B} (P:A -> B -> Prop) (fields:list (string*A)) ts f v
        (dec:forall a b:string, {a = b} + {a <> b}) :
    Forall2 P (map snd fields) ts ->
    assoc_lookupr string_dec fields f = Some v ->
    exists t, assoc_lookupr dec (combine (map fst fields) ts) f = Some t /\ P v t.
  Proof.
    revert ts; induction fields as [|[a e] fields IH]; simpl; intros ts Hts Hf;
      [ discriminate | ].
    inversion Hts as [|? t ? ts' He Hts']; subst; simpl.
    destruct (assoc_lookupr string_dec fields f) as [v'| ] eqn:Ef.
    - inversion Hf; subst v'.
      destruct (IH ts' Hts' eq_refl) as [t' [H1 H2]].
      exists t'; rewrite H1; auto.
    - assert (N: assoc_lookupr dec (combine (map fst fields) ts') f = None).
      { apply assoc_lookupr_none_nin in Ef.
        apply assoc_lookupr_nin_none.
        intros inn; apply Ef.
        unfold domain in *; rewrite in_map_iff in inn.
        destruct inn as [[k d] [<- inn]].
        apply in_combine_l in inn; trivial. }
      rewrite N.
      destruct (string_dec f a); [ | discriminate ].
      inversion Hf; subst.
      exists t; split; trivial.
      destruct (dec a a); congruence.
  Qed.

  (** The replacement keeps the type, in an environment where [x] has a record
      type whose fields are the types of the replacing expressions. *)
  Lemma tlet_rec_dots_replace_type τcenv x fields stop τenv k rl pf :
    ~ In x stop ->
    (forall f v, assoc_lookupr string_dec fields f = Some v ->
                 (forall w, In w (nnrc_free_vars v) -> In w stop)
                 /\ exists t, assoc_lookupr ODT_eqdec rl f = Some t
                              /\ nnrc_type τcenv τenv v t) ->
    forall e l1 τ,
      ~ In x (domain l1) ->
      (forall v, In v (domain l1) -> ~ In v stop) ->
      nnrc_type τcenv (l1 ++ (x, Rec k rl pf) :: τenv) e τ ->
      nnrc_type τcenv (l1 ++ (x, Rec k rl pf) :: τenv)
                (nnrc_let_rec_dots_replace x fields stop e) τ.
  Proof.
    intros Hx Hfields.
    induction e; intros l1 τ Hl1x Hl1 Ht; cbn [nnrc_let_rec_dots_replace]; trivial.
    - unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor; [ eassumption | | ].
      + apply (IHe1 l1 _ Hl1x Hl1); trivial.
      + apply (IHe2 l1 _ Hl1x Hl1); trivial.
    - assert (Hrec: nnrc_type τcenv (l1 ++ (x, Rec k rl pf) :: τenv)
                              (NNRCUnop u (nnrc_let_rec_dots_replace x fields stop e)) τ).
      { unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
        econstructor; [ eassumption | ].
        apply (IHe l1 _ Hl1x Hl1); trivial. }
      destruct u; try exact Hrec.
      destruct e; try exact Hrec.
      destruct (string_dec v x); trivial.
      subst v.
      match goal with
      | |- context [match ?a with _ => _ end] => destruct a as [w| ] eqn:E
      end; [ | exact Ht ].
      destruct (Hfields _ _ E) as [Fw [t [Hr Hw]]].
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with
      | B : unary_op_type (OpDot _) _ _ |- _ => inversion B; subst
      end.
      match goal with
      | A : nnrc_core_type _ _ (NNRCVar x) _ |- _ => inversion A; subst
      end.
      match goal with
      | A : lookup _ _ x = Some _ |- _ =>
        rewrite (let_rec_dots_lookup_app _ l1 _ x Hl1x) in A; simpl in A;
          match type of A with
          | (if ?c then _ else _) = _ => destruct c; [ | congruence ]
          end;
          match type of A with
          | Some ?a = Some ?b => assert (EE: a = b) by congruence
          end
      end.
      apply Rec_inv in EE; destruct EE; subst.
      assert (τ = t).
      { match goal with
        | A : tdot _ _ = Some τ |- _ => unfold tdot, edot in A;
            assert (Some τ = Some t) by (etransitivity; [ symmetry; exact A | exact Hr ])
        end.
        congruence. }
      subst t.
      match goal with
      | |- context [l1 ++ (x, ?r) :: τenv] =>
        change ((x, r) :: τenv) with (((x, r) :: nil) ++ τenv)
      end.
      rewrite app_assoc.
      apply tlet_rec_dots_type_remove; [ | exact Hw ].
      intros z; unfold domain; rewrite map_app, in_app_iff; simpl.
      intros [inz|[<-|[]]] infv.
      + apply (Hl1 z); auto.
      + auto.
    - unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor.
      + apply (IHe1 l1 _ Hl1x Hl1); eassumption.
      + destruct (string_dec v x); trivial.
        destruct (in_dec string_dec v stop); trivial.
        apply (fun H1 H2 => IHe2 ((v,τ₁)::l1) τ H1 H2); trivial.
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
    - unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor.
      + apply (IHe1 l1 _ Hl1x Hl1); eassumption.
      + destruct (string_dec v x); trivial.
        destruct (in_dec string_dec v stop); trivial.
        apply (fun H1 H2 => IHe2 ((v,τ₁)::l1) τ₂ H1 H2); trivial.
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
    - unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor.
      + apply (IHe1 l1 _ Hl1x Hl1); trivial.
      + apply (IHe2 l1 _ Hl1x Hl1); trivial.
      + apply (IHe3 l1 _ Hl1x Hl1); trivial.
    - unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor.
      + apply (IHe1 l1 _ Hl1x Hl1); eassumption.
      + destruct (string_dec v x); trivial.
        destruct (in_dec string_dec v stop); trivial.
        apply (fun H1 H2 => IHe2 ((v,τl)::l1) τ H1 H2); trivial.
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
      + destruct (string_dec v0 x); trivial.
        destruct (in_dec string_dec v0 stop); trivial.
        apply (fun H1 H2 => IHe3 ((v0,τr)::l1) τ H1 H2); trivial.
        * simpl; intros [?|?]; [ congruence | tauto ].
        * simpl; intros w [<-|inw]; auto.
  Qed.

  (** [let x = T in e ≡ let x = T in e[x.fᵢ := vᵢ]], where [T] is a tree of
      record constructions [[fᵢ:vᵢ]] in which [x] is not free. *)
  Lemma tnnrc_let_rec_dots_law x t body fields :
    nnrc_let_rec_dots_fields t = Some fields ->
    ~ In x (nnrc_free_vars t) ->
    tnnrc_rewrites_to (NNRCLet x t body)
                      (NNRCLet x t (nnrc_let_rec_dots_replace x fields (nnrc_free_vars t) body)).
  Proof.
    intros Htr Hx.
    apply nnrc_rewrites_typed_with_untyped.
    - apply nnrc_let_rec_dots_law; trivial.
    - intros τcenv τenv τout Ht.
      unfold nnrc_type in Ht |- *; simpl in Ht |- *; inversion Ht; subst.
      econstructor; [ eassumption | ].
      match goal with
      | A : nnrc_core_type _ _ (nnrc_to_nnrc_base t) _ |- _ =>
        destruct (tlet_rec_dots_tree_type τcenv τenv t fields _ Htr A)
          as [ts [k [rl [pf [E [Fa Hr]]]]]]
      end.
      subst.
      apply (fun H1 H2 H3 H4 =>
               tlet_rec_dots_replace_type τcenv x fields (nnrc_free_vars t) τenv k rl pf
                                          H1 H2 body nil τout H3 H4 H5).
      + exact Hx.
      + intros f v Hf; split.
        * intros w inw.
          apply (nnrc_let_rec_dots_fields_free_vars t fields Htr w v); trivial.
          apply assoc_lookupr_in in Hf.
          apply (in_map snd) in Hf; trivial.
        * destruct (tlet_rec_dots_lookup_types _ fields ts f v ODT_eqdec Fa Hf) as [τf [H1 H2]].
          exists τf; split; trivial.
          etransitivity; [ apply Hr | exact H1 ].
      + simpl; tauto.
      + simpl; tauto.
  Qed.

End TNNRCRewrite.

Global Hint Rewrite @tsigma_to_if_arrow : nnrc_rew.
Global Hint Rewrite @tfor_singleton_to_let_arrow : nnrc_rew.

