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
Require Bool.
Require Import Lia.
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
    
  (** ** Guards (see [nnrc_guard] in NNRCRewrite) *)

  (** The variables that a well typed guard adds to the environment. *)
  Definition tnnrc_guard_type (τcenv Γ:tbindings) (g:nnrc_guard) (δ:tbindings) : Prop :=
    match g with
    | GuardThen e1 | GuardElse e1 => nnrc_type τcenv Γ e1 Bool /\ δ = nil
    | GuardLeft e1 xl _ =>
      exists τl τr, nnrc_type τcenv Γ e1 (Either τl τr) /\ δ = (xl,τl)::nil
    | GuardRight e1 _ xr =>
      exists τl τr, nnrc_type τcenv Γ e1 (Either τl τr) /\ δ = (xr,τr)::nil
    | GuardLet x e1 => exists σ, nnrc_type τcenv Γ e1 σ /\ δ = (x,σ)::nil
    end.

  (** A test guard also has the empty bag as a result. *)
  Definition tnnrc_guard_result (g:nnrc_guard) (τ:rtype) : Prop :=
    match g with
    | GuardLet _ _ => True
    | _ => data_type (dcoll nil) τ
    end.

  (** What a guard does: [None] fails, [Some None] is the empty bag, and
      [Some (Some δ)] runs the expression below with [δ] added. *)
  Definition nnrc_guard_run (cenv env:bindings) (g:nnrc_guard)
    : option (option bindings) :=
    match g with
    | GuardThen e1 =>
      match @nnrc_eval _ brand_relation_brands cenv env e1 with
      | Some (dbool true) => Some (Some nil)
      | Some (dbool false) => Some None
      | _ => None
      end
    | GuardElse e1 =>
      match @nnrc_eval _ brand_relation_brands cenv env e1 with
      | Some (dbool true) => Some None
      | Some (dbool false) => Some (Some nil)
      | _ => None
      end
    | GuardLeft e1 xl _ =>
      match @nnrc_eval _ brand_relation_brands cenv env e1 with
      | Some (dleft d) => Some (Some ((xl,d)::nil))
      | Some (dright _) => Some None
      | _ => None
      end
    | GuardRight e1 _ xr =>
      match @nnrc_eval _ brand_relation_brands cenv env e1 with
      | Some (dleft _) => Some None
      | Some (dright d) => Some (Some ((xr,d)::nil))
      | _ => None
      end
    | GuardLet x e1 =>
      match @nnrc_eval _ brand_relation_brands cenv env e1 with
      | Some d => Some (Some ((x,d)::nil))
      | None => None
      end
    end.

  Lemma nnrc_guard_plug_eval cenv env g e :
    @nnrc_eval _ brand_relation_brands cenv env (nnrc_guard_plug g e)
    = match nnrc_guard_run cenv env g with
      | None => None
      | Some None => Some (dcoll nil)
      | Some (Some δ) => @nnrc_eval _ brand_relation_brands cenv (δ ++ env) e
      end.
  Proof.
    unfold nnrc_eval.
    destruct g; simpl; unfold nnrc_eval, olift;
      destruct (nnrc_core_eval brand_relation_brands cenv env (nnrc_to_nnrc_base n))
      as [d| ]; trivial; destruct d; trivial.
    all: destruct b; reflexivity.
  Qed.

  Lemma tnnrc_guard_plug_type_inv τcenv Γ g e τ :
    nnrc_type τcenv Γ (nnrc_guard_plug g e) τ ->
    exists δ, tnnrc_guard_type τcenv Γ g δ
              /\ tnnrc_guard_result g τ
              /\ nnrc_type τcenv (δ ++ Γ) e τ.
  Proof.
    unfold tnnrc_guard_type, tnnrc_guard_result, nnrc_type.
    destruct g; simpl; intros typ; inversion typ; subst; simpl;
      try match goal with
          | [ H : nnrc_core_type _ _ (NNRCConst _) _ |- _ ] =>
            inversion H; subst
          end.
    - exists nil; simpl; repeat split; trivial.
    - exists nil; simpl; repeat split; trivial.
    - eexists ((v,_)::nil); simpl; repeat split; eauto.
    - eexists ((v0,_)::nil); simpl; repeat split; eauto.
    - eexists ((v,_)::nil); simpl; repeat split; eauto.
  Qed.

  Lemma tnnrc_guard_plug_type τcenv Γ g δ e τ :
    tnnrc_guard_type τcenv Γ g δ ->
    tnnrc_guard_result g τ ->
    nnrc_type τcenv (δ ++ Γ) e τ ->
    nnrc_type τcenv Γ (nnrc_guard_plug g e) τ.
  Proof.
    unfold tnnrc_guard_type, tnnrc_guard_result, nnrc_type.
    destruct g; simpl.
    - intros [? ?] ? ?; subst; simpl in *.
      econstructor; eauto. constructor; trivial.
    - intros [? ?] ? ?; subst; simpl in *.
      econstructor; eauto. constructor; trivial.
    - intros (τl&τr&?&?) ? ?; subst; simpl in *.
      econstructor; eauto. constructor; trivial.
    - intros (τl&τr&?&?) ? ?; subst; simpl in *.
      econstructor; eauto. constructor; trivial.
    - intros (σ&?&?) _ ?; subst; simpl in *.
      econstructor; eauto.
  Qed.

  Lemma tnnrc_guard_type_domain τcenv Γ g δ :
    tnnrc_guard_type τcenv Γ g δ -> domain δ = nnrc_guard_binds g.
  Proof.
    destruct g; simpl.
    - intros [_ ?]; subst; reflexivity.
    - intros [_ ?]; subst; reflexivity.
    - intros (?&?&_&?); subst; reflexivity.
    - intros (?&?&_&?); subst; reflexivity.
    - intros (?&_&?); subst; reflexivity.
  Qed.

  Lemma tnnrc_guard_run_typed τcenv Γ g δ cenv env :
    tnnrc_guard_type τcenv Γ g δ ->
    bindings_type cenv τcenv ->
    bindings_type env Γ ->
    nnrc_guard_run cenv env g = Some None
    \/ exists δv, nnrc_guard_run cenv env g = Some (Some δv)
                  /\ domain δv = nnrc_guard_binds g
                  /\ bindings_type (δv ++ env) (δ ++ Γ).
  Proof.
    intros typ tc te.
    destruct g; simpl in *.
    - destruct typ as [typ ?]; subst.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ tc te typ) as [d [ev dt]].
      rewrite ev.
      apply data_type_Bool_inv in dt; destruct dt as [b ?]; subst.
      destruct b; [right|left]; trivial.
      exists nil; simpl; auto.
    - destruct typ as [typ ?]; subst.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ tc te typ) as [d [ev dt]].
      rewrite ev.
      apply data_type_Bool_inv in dt; destruct dt as [b ?]; subst.
      destruct b; [left|right]; trivial.
      exists nil; simpl; auto.
    - destruct typ as (τl&τr&typ&?); subst.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ tc te typ) as [d [ev dt]].
      rewrite ev.
      apply data_type_Either_inv in dt.
      destruct dt as [[dd [? dt]]|[dd [? dt]]]; subst; [right|left]; trivial.
      exists ((v,dd)::nil); simpl; repeat split; trivial.
      constructor; simpl; auto.
    - destruct typ as (τl&τr&typ&?); subst.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ tc te typ) as [d [ev dt]].
      rewrite ev.
      apply data_type_Either_inv in dt.
      destruct dt as [[dd [? dt]]|[dd [? dt]]]; subst; [left|right]; trivial.
      exists ((v0,dd)::nil); simpl; repeat split; trivial.
      constructor; simpl; auto.
    - destruct typ as (σ&typ&?); subst.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ tc te typ) as [d [ev dt]].
      rewrite ev.
      right.
      exists ((v,d)::nil); simpl; repeat split; trivial.
      constructor; simpl; auto.
  Qed.

  Lemma vars_disjoint_not_in l1 l2 x :
    vars_disjoint l1 l2 = true -> In x l1 -> ~ In x l2.
  Proof.
    unfold vars_disjoint; rewrite forallb_forall; intros H inn.
    specialize (H x inn).
    destruct (in_dec string_eqdec x l2); [discriminate|trivial].
  Qed.

  Lemma not_in_vars_disjoint l1 l2 :
    (forall x, In x l1 -> ~ In x l2) -> vars_disjoint l1 l2 = true.
  Proof.
    unfold vars_disjoint; rewrite forallb_forall; intros H x inn.
    destruct (in_dec string_eqdec x l2); trivial.
    elim (H x inn); trivial.
  Qed.

  (** A guard's variables do not matter to a head that does not use them. *)
  Lemma tnnrc_type_skip_guard τcenv Γ g δ e τ :
    domain δ = nnrc_guard_binds g ->
    vars_disjoint (nnrc_guard_binds g) (nnrc_free_vars e) = true ->
    (nnrc_type τcenv (δ ++ Γ) e τ <-> nnrc_type τcenv Γ e τ).
  Proof.
    intros dom disj.
    assert (len:(length (nnrc_guard_binds g) <= 1)%nat)
      by (destruct g; simpl; auto).
    rewrite <- dom in disj, len.
    destruct δ as [ |[x σ] [ |? ?]]; simpl in *; [reflexivity| |lia].
    apply (nnrc_type_remove_free_env nil x σ Γ).
    apply (vars_disjoint_not_in (x::nil) (nnrc_free_vars e) x disj); simpl; auto.
  Qed.

  Lemma nnrc_eval_skip_guard cenv env g (δv:bindings) e :
    domain δv = nnrc_guard_binds g ->
    vars_disjoint (nnrc_guard_binds g) (nnrc_free_vars e) = true ->
    @nnrc_eval _ brand_relation_brands cenv (δv ++ env) e
    = @nnrc_eval _ brand_relation_brands cenv env e.
  Proof.
    intros dom disj.
    assert (len:(length (nnrc_guard_binds g) <= 1)%nat)
      by (destruct g; simpl; auto).
    rewrite <- dom in disj, len.
    destruct δv as [ |[x d] [ |? ?]]; simpl in *; [reflexivity| |lia].
    apply (nnrc_eval_remove_free_env nil x d env).
    apply (vars_disjoint_not_in (x::nil) (nnrc_free_vars e) x disj); simpl; auto.
  Qed.

  Lemma nnrc_guard_run_skip_guard cenv env g1 (δv:bindings) g2 :
    domain δv = nnrc_guard_binds g1 ->
    vars_disjoint (nnrc_guard_binds g1) (nnrc_free_vars (nnrc_guard_head g2)) = true ->
    nnrc_guard_run cenv (δv ++ env) g2 = nnrc_guard_run cenv env g2.
  Proof.
    intros dom disj.
    destruct g2; simpl in *;
      rewrite (nnrc_eval_skip_guard _ _ g1) by trivial; reflexivity.
  Qed.

  Lemma tnnrc_guard_type_skip_guard τcenv Γ g1 δ1 g2 δ2 :
    domain δ1 = nnrc_guard_binds g1 ->
    vars_disjoint (nnrc_guard_binds g1) (nnrc_free_vars (nnrc_guard_head g2)) = true ->
    (tnnrc_guard_type τcenv (δ1 ++ Γ) g2 δ2 <-> tnnrc_guard_type τcenv Γ g2 δ2).
  Proof.
    intros dom disj.
    assert (skip:forall t,
               nnrc_type τcenv (δ1 ++ Γ) (nnrc_guard_head g2) t
               <-> nnrc_type τcenv Γ (nnrc_guard_head g2) t)
      by (intros; apply (tnnrc_type_skip_guard _ _ g1); trivial).
    destruct g2; simpl in *.
    - rewrite skip; reflexivity.
    - rewrite skip; reflexivity.
    - split; intros (τl&τr&typ&?); exists τl, τr; split; trivial; apply skip; trivial.
    - split; intros (τl&τr&typ&?); exists τl, τr; split; trivial; apply skip; trivial.
    - split; intros (σ&typ&?); exists σ; split; trivial; apply skip; trivial.
  Qed.

  (* The variables of two guards can be exchanged above an expression that
     does not use a variable bound by both. *)
  Lemma nnrc_guard_swap_ok_lookup {A} g1 g2 e (l1 l2 l:list (string*A)) :
    nnrc_guard_swap_ok g1 g2 e = true ->
    domain l1 = nnrc_guard_binds g1 ->
    domain l2 = nnrc_guard_binds g2 ->
    l2 ++ l1 ++ l = l1 ++ l2 ++ l
    \/ (exists x a b, l1 = (x,a)::nil /\ l2 = (x,b)::nil /\ ~ In x (nnrc_free_vars e))
    \/ (exists x y a b, l1 = (x,a)::nil /\ l2 = (y,b)::nil /\ x <> y).
  Proof.
    intros ok dom1 dom2.
    apply Bool.andb_true_iff in ok; destruct ok as [_ ok].
    rewrite forallb_forall in ok.
    assert (len:forall g, (length (nnrc_guard_binds g) <= 1)%nat)
      by (destruct g; simpl; auto).
    generalize (len g1), (len g2); rewrite <- dom1, <- dom2; intros len1 len2.
    destruct l1 as [ |[x a] [ |? ?]]; simpl in len1; [left; reflexivity| |lia].
    destruct l2 as [ |[y b] [ |? ?]]; simpl in len2; [left; reflexivity| |lia].
    right.
    destruct (string_dec x y); [subst; left|right].
    - exists y, a, b; repeat split.
      specialize (ok y); rewrite <- dom1, <- dom2 in ok; simpl in ok.
      specialize (ok (or_introl eq_refl)).
      destruct (string_eqdec y y); [ |congruence].
      destruct (in_dec string_eqdec y (nnrc_free_vars e)); [discriminate|trivial].
    - exists x, y, a, b; auto.
  Qed.

  (** Two guards can be exchanged when neither captures a variable. *)
  Lemma tnnrc_guard_swap g1 g2 e :
    nnrc_guard_swap_ok g1 g2 e = true ->
    vars_disjoint (nnrc_guard_binds g1) (nnrc_free_vars (nnrc_guard_head g2)) = true ->
    tnnrc_rewrites_to (nnrc_guard_plug g1 (nnrc_guard_plug g2 e))
                      (nnrc_guard_plug g2 (nnrc_guard_plug g1 e)).
  Proof.
    intros ok disj1 τcenv Γ τ typ.
    assert (disj2:vars_disjoint (nnrc_guard_binds g2)
                                (nnrc_free_vars (nnrc_guard_head g1)) = true)
      by (apply Bool.andb_true_iff in ok; tauto).
    apply tnnrc_guard_plug_type_inv in typ.
    destruct typ as [δ1 [gt1 [gr1 typ]]].
    apply tnnrc_guard_plug_type_inv in typ.
    destruct typ as [δ2 [gt2 [gr2 typ]]].
    assert (dom1:=tnnrc_guard_type_domain _ _ _ _ gt1).
    assert (dom2:=tnnrc_guard_type_domain _ _ _ _ gt2).
    apply (tnnrc_guard_type_skip_guard _ _ g1) in gt2; trivial.
    split.
    - apply (tnnrc_guard_plug_type _ _ _ δ2); trivial.
      apply (tnnrc_guard_plug_type _ _ _ δ1); trivial.
      + apply (tnnrc_guard_type_skip_guard _ _ g2); trivial.
      + destruct (nnrc_guard_swap_ok_lookup g1 g2 e δ1 δ2 Γ ok dom1 dom2)
          as [eqq|[(x&a&b&?&?&nin)|(x&y&a&b&?&?&neq)]].
        * rewrite <- eqq; trivial.
        * subst; simpl in *.
          apply (nnrc_type_remove_free_env nil x a ((x,b)::Γ)); trivial; simpl.
          apply (nnrc_type_remove_free_env nil x b Γ); trivial; simpl.
          apply (nnrc_type_remove_free_env nil x b ((x,a)::Γ)) in typ; trivial;
            simpl in typ.
          apply (nnrc_type_remove_free_env nil x a Γ) in typ; trivial.
        * subst; simpl in *.
          apply (nnrc_type_swap_neq nil x a y b Γ); trivial.
    - intros cenv env tc te.
      repeat rewrite nnrc_guard_plug_eval.
      destruct (tnnrc_guard_run_typed _ _ _ _ _ _ gt1 tc te)
        as [run1|(v1&run1&vdom1&_)];
        destruct (tnnrc_guard_run_typed _ _ _ _ _ _ gt2 tc te)
          as [run2|(v2&run2&vdom2&_)];
        rewrite run1, run2; trivial.
      + rewrite nnrc_guard_plug_eval.
        rewrite (nnrc_guard_run_skip_guard _ _ g2) by trivial.
        rewrite run1; trivial.
      + rewrite nnrc_guard_plug_eval.
        rewrite (nnrc_guard_run_skip_guard _ _ g1) by trivial.
        rewrite run2; trivial.
      + repeat rewrite nnrc_guard_plug_eval.
        rewrite (nnrc_guard_run_skip_guard _ _ g1) by trivial.
        rewrite (nnrc_guard_run_skip_guard _ _ g2) by trivial.
        rewrite run1, run2.
        destruct (nnrc_guard_swap_ok_lookup g1 g2 e v1 v2 env ok vdom1 vdom2)
          as [eqq|[(x&a&b&?&?&nin)|(x&y&a&b&?&?&neq)]].
        * rewrite eqq; trivial.
        * subst; simpl in *.
          transitivity (@nnrc_eval _ brand_relation_brands cenv env e).
          -- rewrite (nnrc_eval_remove_free_env nil x b ((x,a)::env)) by trivial.
             apply (nnrc_eval_remove_free_env nil x a env); trivial.
          -- symmetry.
             rewrite (nnrc_eval_remove_free_env nil x a ((x,b)::env)) by trivial.
             apply (nnrc_eval_remove_free_env nil x b env); trivial.
        * subst; simpl in *.
          apply (nnrc_eval_swap_neq nil y b x a env).
          apply not_eq_sym; trivial.
  Qed.

  (** A rewrite below a guard is a rewrite of the whole expression. *)
  Lemma tnnrc_guard_plug_rewrites g e1 e2 :
    tnnrc_rewrites_to e1 e2 ->
    tnnrc_rewrites_to (nnrc_guard_plug g e1) (nnrc_guard_plug g e2).
  Proof.
    intros rr.
    destruct g; simpl.
    - apply tproper_NNRCIf; trivial; reflexivity.
    - apply tproper_NNRCIf; trivial; reflexivity.
    - apply tproper_NNRCEither; trivial; reflexivity.
    - apply tproper_NNRCEither; trivial; reflexivity.
    - apply tproper_NNRCLet; trivial; reflexivity.
  Qed.

  Lemma nnrc_is_nil_eq e : nnrc_is_nil e = true -> e = NNRCConst (dcoll nil).
  Proof.
    destruct e; try discriminate.
    destruct d; try discriminate.
    destruct l; try discriminate.
    reflexivity.
  Qed.

  Lemma nnrc_first_guard_step_correct bound g e below g' e' :
    (forall g'' e'',
        below = Some (g'',e'') ->
        tnnrc_rewrites_to e (nnrc_guard_plug g'' e'')
        /\ vars_disjoint (nnrc_free_vars (nnrc_guard_head g''))
                         (nnrc_guard_binds g ++ bound) = true) ->
    nnrc_first_guard_step bound g e below = Some (g',e') ->
    tnnrc_rewrites_to (nnrc_guard_plug g e) (nnrc_guard_plug g' e')
    /\ vars_disjoint (nnrc_free_vars (nnrc_guard_head g')) bound = true.
  Proof.
    unfold nnrc_first_guard_step; intros IH eqq.
    case_eq (vars_disjoint (nnrc_free_vars (nnrc_guard_head g)) bound);
      intros disj; rewrite disj in eqq.
    - inversion eqq; subst; split; trivial; reflexivity.
    - destruct below as [[g'' e'']| ]; [ |discriminate].
      case_eq (nnrc_guard_swap_ok g g'' e''); intros ok; rewrite ok in eqq;
        [ |discriminate].
      inversion eqq; subst; clear eqq.
      destruct (IH _ _ eq_refl) as [rr disj'].
      assert (d1:vars_disjoint (nnrc_guard_binds g)
                               (nnrc_free_vars (nnrc_guard_head g')) = true).
      { apply not_in_vars_disjoint; intros x inn inn'.
        apply (vars_disjoint_not_in _ _ x disj' inn').
        apply in_or_app; auto. }
      split.
      + transitivity (nnrc_guard_plug g (nnrc_guard_plug g' e'')).
        * apply tnnrc_guard_plug_rewrites; trivial.
        * apply tnnrc_guard_swap; trivial.
      + apply not_in_vars_disjoint; intros x inn inn'.
        apply (vars_disjoint_not_in _ _ x disj' inn).
        apply in_or_app; auto.
  Qed.

  (** The guard found by [nnrc_first_guard] can be moved to the top, and
      does not use the variables of [bound]. *)
  Lemma tnnrc_first_guard_correct e : forall bound g e',
      nnrc_first_guard bound e = Some (g,e') ->
      tnnrc_rewrites_to e (nnrc_guard_plug g e')
      /\ vars_disjoint (nnrc_free_vars (nnrc_guard_head g)) bound = true.
  Proof.
    induction e as [ | | | | |x e1 IHe1 e2 IHe2| |e1 IHe1 e2 IHe2 e3 IHe3
                    |e1 IHe1 xl e2 IHe2 xr e3 IHe3| ];
      simpl; intros bound g e' eqq; try discriminate.
    - apply (nnrc_first_guard_step_correct bound (GuardLet x e1) e2
               (nnrc_first_guard (x::bound) e2)) in eqq; trivial.
      intros ? ? ?; apply IHe2; trivial.
    - case_eq (nnrc_is_nil e3); intros nil3; rewrite nil3 in eqq.
      + apply nnrc_is_nil_eq in nil3; subst e3.
        apply (nnrc_first_guard_step_correct bound (GuardThen e1) e2
                 (nnrc_first_guard bound e2)) in eqq; trivial.
        intros ? ? ?; apply IHe2; trivial.
      + case_eq (nnrc_is_nil e2); intros nil2; rewrite nil2 in eqq;
          [ |discriminate].
        apply nnrc_is_nil_eq in nil2; subst e2.
        apply (nnrc_first_guard_step_correct bound (GuardElse e1) e3
                 (nnrc_first_guard bound e3)) in eqq; trivial.
        intros ? ? ?; apply IHe3; trivial.
    - case_eq (nnrc_is_nil e3); intros nil3; rewrite nil3 in eqq.
      + apply nnrc_is_nil_eq in nil3; subst e3.
        apply (nnrc_first_guard_step_correct bound (GuardLeft e1 xl xr) e2
                 (nnrc_first_guard (xl::bound) e2)) in eqq; trivial.
        intros ? ? ?; apply IHe2; trivial.
      + case_eq (nnrc_is_nil e2); intros nil2; rewrite nil2 in eqq;
          [ |discriminate].
        apply nnrc_is_nil_eq in nil2; subst e2.
        apply (nnrc_first_guard_step_correct bound (GuardRight e1 xl xr) e3
                 (nnrc_first_guard (xr::bound) e3)) in eqq; trivial.
        intros ? ? ?; apply IHe3; trivial.
  Qed.

  Lemma flatten_for_empty (f:data -> option data) c :
    (forall d, f d = Some (dcoll nil)) ->
    olift (fun d => unary_op_eval brand_relation_brands OpFlatten d)
          (lift dcoll (lift_map f c))
    = Some (dcoll nil).
  Proof.
    intros H.
    assert (eqq:exists l, lift_map f c = Some l /\ oflatten l = Some nil).
    { induction c as [ |d c [l [eq1 eq2]]]; simpl.
      - exists nil; auto.
      - rewrite H, eq1; simpl.
        exists (dcoll nil :: l); split; trivial.
        apply (oflatten_cons nil l nil eq2). }
    destruct eqq as [l [eq1 eq2]].
    rewrite eq1; simpl.
    rewrite eq2; reflexivity.
  Qed.

  (** A guard that does not depend on the iteration is moved out of a loop
      whose results are flattened. *)
  Lemma tnnrc_flatten_for_guard g x e1 e2 :
    vars_disjoint (nnrc_free_vars (nnrc_guard_head g)) (x::nil) = true ->
    vars_disjoint (nnrc_guard_binds g) (x :: nnrc_free_vars e1) = true ->
    tnnrc_rewrites_to
      (NNRCUnop OpFlatten (NNRCFor x e1 (nnrc_guard_plug g e2)))
      (nnrc_guard_plug g (NNRCUnop OpFlatten (NNRCFor x e1 e2))).
  Proof.
    intros disjx disj τcenv Γ τ typ.
    assert (xhead:vars_disjoint (nnrc_guard_binds (GuardLet x e1))
                                (nnrc_free_vars (nnrc_guard_head g)) = true).
    { apply not_in_vars_disjoint; simpl; intros y [?|[]] inn; subst.
      apply (vars_disjoint_not_in _ _ y disjx inn); simpl; auto. }
    assert (ge1:vars_disjoint (nnrc_guard_binds g) (nnrc_free_vars e1) = true).
    { apply not_in_vars_disjoint; intros y inn inn'.
      apply (vars_disjoint_not_in _ _ y disj inn); simpl; auto. }
    assert (gx:~ In x (nnrc_guard_binds g)).
    { intros inn.
      apply (vars_disjoint_not_in _ _ x disj inn); simpl; auto. }
    unfold nnrc_type in typ; simpl in typ.
    inversion typ as [ | | | |? ? ? ? ? optyp typfor| | | | ]; subst; clear typ.
    inversion typfor as [ | | | | | |t1 t2 ? ? ? ? typ1 typ2 | | ]; subst; clear typfor.
    change (nnrc_type τcenv Γ e1 (Coll t1)) in typ1.
    change (nnrc_type τcenv ((x,t1)::Γ) (nnrc_guard_plug g e2) t2) in typ2.
    apply tnnrc_guard_plug_type_inv in typ2.
    destruct typ2 as [δ [gt [_ typ2]]].
    assert (dom:=tnnrc_guard_type_domain _ _ _ _ gt).
    apply (tnnrc_guard_type_skip_guard τcenv Γ (GuardLet x e1) ((x,t1)::nil))
      in gt; trivial.
    assert (len:(length δ <= 1)%nat).
    { rewrite <- domain_length, dom; destruct g; simpl; auto. }
    split.
    - apply (tnnrc_guard_plug_type _ _ _ δ); trivial.
      + inversion optyp; subst; destruct g; simpl; trivial;
          constructor; constructor.
      + unfold nnrc_type; simpl.
        econstructor; [exact optyp| ].
        econstructor.
        * apply (tnnrc_type_skip_guard τcenv Γ g δ e1); trivial.
          exact typ1.
        * destruct δ as [ |[y σ] [ |? ?]]; simpl in len;
            [exact typ2| |lia].
          apply (nnrc_type_swap_neq nil y σ x t1 Γ); trivial.
          intros ?; subst; apply gx; rewrite <- dom; simpl; auto.
    - intros cenv env tc te.
      rewrite nnrc_guard_plug_eval.
      destruct (typed_nnrc_yields_typed_data _ _ _ _ tc te typ1)
        as [d1 [ev1 dt1]].
      assert (isc:exists c, d1 = dcoll c).
      { inversion dt1; subst; eauto. }
      destruct isc as [c ?]; subst.
      assert (run:forall d, nnrc_guard_run cenv ((x,d)::env) g
                            = nnrc_guard_run cenv env g).
      { intros d.
        apply (nnrc_guard_run_skip_guard cenv env (GuardLet x e1) ((x,d)::nil));
          trivial. }
      assert (lhs:@nnrc_eval _ brand_relation_brands cenv env
                    (NNRCUnop OpFlatten (NNRCFor x e1 (nnrc_guard_plug g e2)))
                  = olift (fun d => unary_op_eval brand_relation_brands OpFlatten d)
                          (lift dcoll (lift_map (fun d =>
                             @nnrc_eval _ brand_relation_brands cenv ((x,d)::env)
                                        (nnrc_guard_plug g e2)) c))).
      { unfold nnrc_eval in *; simpl; rewrite ev1; reflexivity. }
      rewrite lhs; clear lhs.
      destruct (tnnrc_guard_run_typed _ _ _ _ _ _ gt tc te)
        as [run1|(v1&run1&vdom&_)]; rewrite run1.
      + apply flatten_for_empty; intros d.
        rewrite nnrc_guard_plug_eval, run, run1; reflexivity.
      + assert (ev1':@nnrc_eval _ brand_relation_brands cenv (v1 ++ env) e1
                     = Some (dcoll c)).
        { rewrite (nnrc_eval_skip_guard cenv env g v1 e1); trivial. }
        unfold nnrc_eval at 2; simpl.
        unfold nnrc_eval in ev1'; rewrite ev1'.
        f_equal; f_equal.
        apply lift_map_ext; intros d _.
        rewrite nnrc_guard_plug_eval, run, run1.
        assert (vlen:(length v1 <= 1)%nat).
        { rewrite <- domain_length, vdom; destruct g; simpl; auto. }
        destruct v1 as [ |[y b] [ |? ?]]; simpl in vlen; [reflexivity| |lia].
        apply (nnrc_eval_swap_neq nil y b x d env).
        intros ?; subst; apply gx; rewrite <- vdom; simpl; auto.
  Qed.

End TNNRCRewrite.

Global Hint Rewrite @tsigma_to_if_arrow : nnrc_rew.
Global Hint Rewrite @tfor_singleton_to_let_arrow : nnrc_rew.

