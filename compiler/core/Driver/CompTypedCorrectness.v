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

(** The path of the driver from NRAEnv to ImpEJson with the optimizers on
    preserves the result of a well-typed plan.

    [CompCorrectness] relates a query and its compiled form on every input. The
    optimizers are correct on typed plans and typed inputs only, hence are not
    recorded as correct there. Here, the plan has a type and so do the
    constants: each stage up to the last typed optimizer preserves the type of
    the query, so that the theorem of the next optimizer applies. *)

Require Import String.
Require Import List.
Require Import EquivDec.

(* Common libraries *)
Require Import Utils.
Require Import DataSystem.
Require Import EJsonSystem.

(* Languages *)
Require Import cNRAEnvSystem.
Require Import cNNRCSystem.
Require Import NRAEnvSystem.
Require Import NNRCSystem.
Require Import NNRSSystem.
Require Import NNRSimpSystem.
Require Import ImpRuntime.
Require Import NNRCMRRuntime.
Require Import DNNRCRuntime.
Require Import tDNNRCRuntime.

(* Translations *)
Require Import cNRAEnvtocNNRC.
Require Import NRAEnvtoNNRC.
Require Import NNRCtoNNRS.
Require Import NNRStoNNRSimp.
Require Import NNRSimptoImpData.
Require Import ImpDatatoImpEJson.
Require Import TcNRAEnvtocNNRC.
Require Import TNNRCtoNNRS.
Require Import TNNRStoNNRSimp.

(* Optimizers *)
Require Import NRAEnvOptim.
Require Import NNRCOptim.
Require Import NNRSimpOptim.
Require Import ImpEJsonOptimizer.
Require Import OptimizerLogger.

(* Foreign Datatypes Support *)
Require Import ForeignDataToEJson.
Require Import ForeignToEJsonRuntime.
Require Import ForeignToWasmAst.
Require Import ForeignToReduceOps.
Require Import ForeignToSpark.
Require Import ForeignToJava.
Require Import ForeignToJavaScriptAst.
Require Import ForeignToScala.

(** * Type preservation from NRAEnv to NNRC *)

Section TypedTranslation.
  Local Open Scope list_scope.
  Context {m:basic_model}.
  Context (τc:tbindings).

  (** Typing is monotone in the sub-expressions *)
  Lemma type_cNNRCBinop_mono {tenv b e1 e2 e1' e2' τ} :
    (forall τ', nnrc_core_type τc tenv e1 τ' -> nnrc_core_type τc tenv e1' τ') ->
    (forall τ', nnrc_core_type τc tenv e2 τ' -> nnrc_core_type τc tenv e2' τ') ->
    nnrc_core_type τc tenv (NNRCBinop b e1 e2) τ ->
    nnrc_core_type τc tenv (NNRCBinop b e1' e2') τ.
  Proof.
    intros H1 H2 Ht; inversion Ht; subst; econstructor; eauto.
  Qed.

  Lemma type_cNNRCUnop_mono {tenv u e1 e1' τ} :
    (forall τ', nnrc_core_type τc tenv e1 τ' -> nnrc_core_type τc tenv e1' τ') ->
    nnrc_core_type τc tenv (NNRCUnop u e1) τ ->
    nnrc_core_type τc tenv (NNRCUnop u e1') τ.
  Proof.
    intros H1 Ht; inversion Ht; subst; econstructor; eauto.
  Qed.

  Lemma type_cNNRCLet_mono {tenv v e1 e2 e1' e2' τ} :
    (forall τ', nnrc_core_type τc tenv e1 τ' -> nnrc_core_type τc tenv e1' τ') ->
    (forall τ1 τ', nnrc_core_type τc ((v,τ1)::tenv) e2 τ' -> nnrc_core_type τc ((v,τ1)::tenv) e2' τ') ->
    nnrc_core_type τc tenv (NNRCLet v e1 e2) τ ->
    nnrc_core_type τc tenv (NNRCLet v e1' e2') τ.
  Proof.
    intros H1 H2 Ht; inversion Ht; subst; econstructor; eauto.
  Qed.

  Lemma type_cNNRCFor_mono {tenv v e1 e2 e1' e2' τ} :
    (forall τ', nnrc_core_type τc tenv e1 τ' -> nnrc_core_type τc tenv e1' τ') ->
    (forall τ1 τ', nnrc_core_type τc ((v,τ1)::tenv) e2 τ' -> nnrc_core_type τc ((v,τ1)::tenv) e2' τ') ->
    nnrc_core_type τc tenv (NNRCFor v e1 e2) τ ->
    nnrc_core_type τc tenv (NNRCFor v e1' e2') τ.
  Proof.
    intros H1 H2 Ht; inversion Ht; subst; econstructor; eauto.
  Qed.

  Lemma type_cNNRCIf_mono {tenv e1 e2 e3 e1' e2' e3' τ} :
    (forall τ', nnrc_core_type τc tenv e1 τ' -> nnrc_core_type τc tenv e1' τ') ->
    (forall τ', nnrc_core_type τc tenv e2 τ' -> nnrc_core_type τc tenv e2' τ') ->
    (forall τ', nnrc_core_type τc tenv e3 τ' -> nnrc_core_type τc tenv e3' τ') ->
    nnrc_core_type τc tenv (NNRCIf e1 e2 e3) τ ->
    nnrc_core_type τc tenv (NNRCIf e1' e2' e3') τ.
  Proof.
    intros H1 H2 H3 Ht; inversion Ht; subst; econstructor; eauto.
  Qed.

  Lemma type_cNNRCEither_mono {tenv v1 v2 e1 e2 e3 e1' e2' e3' τ} :
    (forall τ', nnrc_core_type τc tenv e1 τ' -> nnrc_core_type τc tenv e1' τ') ->
    (forall τ1 τ', nnrc_core_type τc ((v1,τ1)::tenv) e2 τ' -> nnrc_core_type τc ((v1,τ1)::tenv) e2' τ') ->
    (forall τ1 τ', nnrc_core_type τc ((v2,τ1)::tenv) e3 τ' -> nnrc_core_type τc ((v2,τ1)::tenv) e3' τ') ->
    nnrc_core_type τc tenv (NNRCEither e1 v1 e2 v2 e3) τ ->
    nnrc_core_type τc tenv (NNRCEither e1' v1 e2' v2 e3') τ.
  Proof.
    intros H1 H2 H3 Ht; inversion Ht; subst; econstructor; eauto.
  Qed.

  (* Looks a variable up in an environment extended with fresh variables *)
  Ltac solve_fresh :=
    simpl; repeat (dest_eqdec; simpl; try congruence); try eassumption; try reflexivity;
    match goal with
    | [ e : _ = _ |- _ ] =>
      exfalso;
      solve [ apply fresh_var_fresh1 in e; exact e
            | apply fresh_var_fresh2 in e; exact e
            | apply fresh_var_fresh3 in e; exact e
            | symmetry in e; apply fresh_var_fresh1 in e; exact e
            | symmetry in e; apply fresh_var_fresh2 in e; exact e
            | symmetry in e; apply fresh_var_fresh3 in e; exact e ]
    end.

  Ltac type_mono :=
    repeat first
      [ assumption
      | match goal with
        | [ IH: context [nraenv_to_nraenv_core ?op],
            Ht: nnrc_core_type _ _ (nraenv_core_to_nnrc_core (nraenv_to_nraenv_core ?op) _ _) _
            |- nnrc_core_type _ _ (nnrc_to_nnrc_base (nraenv_to_nnrc ?op _ _)) _ ] =>
          eapply IH; [ | | exact Ht ]; solve_fresh
        | [ Ht: nnrc_core_type _ _ ?e _ |- nnrc_core_type _ _ ?e' _ ] =>
          revert Ht;
          first [ apply type_cNNRCBinop_mono | apply type_cNNRCUnop_mono
                | apply type_cNNRCLet_mono | apply type_cNNRCFor_mono
                | apply type_cNNRCIf_mono | apply type_cNNRCEither_mono ];
          intros
        end ].

  (** The direct translation and the one through the core language differ
      on group-by and unnest only: what types the second types the first. *)
  Lemma nraenv_to_nnrc_codepaths_type (op:nraenv) :
    forall (vid venv:var) (tenv:tbindings) (τin τenv τout:rtype),
      lookup equiv_dec tenv vid = Some τin ->
      lookup equiv_dec tenv venv = Some τenv ->
      nnrc_core_type τc tenv (nraenv_core_to_nnrc_core (nraenv_to_nraenv_core op) vid venv) τout ->
      nnrc_core_type τc tenv (nnrc_to_nnrc_base (nraenv_to_nnrc op vid venv)) τout.
  Proof.
    Opaque fresh_var.
    Opaque append.
    nraenv_cases (induction op) Case; intros vid venv tenv τin τenv τout Hid Henv Ht;
      try exact Ht;
      try solve [ simpl in *; type_mono ].
    - Case "NRAEnvGroupBy"%string.
      apply (tnraenv_sem_correct_back τc _ tenv vid venv Hid Henv) in Ht.
      apply (type_NRAEnvGroupBy_inv τc τenv τin s l op) in Ht.
      destruct Ht as [k [τl [pf [? [Hsub Hop]]]]]; subst.
      apply (type_NNRCGroupBy τc (k:=k) (pf:=pf) tenv s l); trivial.
      apply (IHop vid venv tenv τin τenv _ Hid Henv).
      apply (tnraenv_sem_correct τc _ tenv vid venv Hid Henv Hop).
    - Case "NRAEnvUnnest"%string.
      simpl in *; type_mono.
      (* The two inner maps use different names for their variable *)
      match goal with
      | [ H: nnrc_core_type _ _ _ _ |- _ ] => inversion H; clear H; subst
      end.
      match goal with
      | [ H: nnrc_core_type _ (_::_::_) _ _ |- _ ] =>
        inversion H; clear H; subst
      end.
      match goal with
      | [ H: nnrc_core_type _ (_::_::_) (NNRCVar _) _ |- _ ] =>
        inversion H; clear H; subst
      end.
      econstructor; [ eassumption | ].
      econstructor; [ eassumption | ].
      econstructor.
      match goal with
      | [ H: lookup _ (_::_::_) _ = _ |- _ ] =>
        simpl in H; simpl; revert H
      end.
      repeat dest_eqdec; congruence.
  Qed.

  Lemma tnraenv_to_nnrc_correct (op:nraenv)
        {vid venv:var} {tenv:tbindings} {τin τenv τout:rtype} :
    lookup equiv_dec tenv vid = Some τin ->
    lookup equiv_dec tenv venv = Some τenv ->
    nraenv_type τc op τenv τin τout ->
    nnrc_type τc tenv (nraenv_to_nnrc op vid venv) τout.
  Proof.
    intros Hid Henv Ht.
    apply (nraenv_to_nnrc_codepaths_type op vid venv tenv τin τenv τout Hid Henv).
    apply (tnraenv_sem_correct τc _ tenv vid venv Hid Henv Ht).
  Qed.

  (** Through the two [let] that bind the initial environment and input *)
  Lemma tnraenv_to_nnrc_top_correct (op:nraenv) {τout:rtype} :
    nraenv_type τc op (Rec Closed nil eq_refl) Unit τout ->
    nnrc_type τc nil (nraenv_to_nnrc_top op) τout.
  Proof.
    intros Ht.
    unfold nnrc_type, nraenv_to_nnrc_top; simpl.
    apply (type_cNNRCLet τc (τ₁:=Rec Closed nil eq_refl)).
    - constructor; simpl.
      apply dtrec_full; constructor.
    - apply (type_cNNRCLet τc (τ₁:=Unit)).
      + constructor; simpl; constructor.
      + apply (tnraenv_to_nnrc_correct op (τin:=Unit) (τenv:=Rec Closed nil eq_refl));
          trivial; reflexivity.
  Qed.

End TypedTranslation.

(** * The driver's path *)

(* Required here because the driver redefines the names of the translations *)
Require Import CompLang.
Require Import CompEnv.
Require Import CompConfig.
Require Import CompDriver.

Section CompTypedCorrectness.
  (* Some useful notations *)
  Local Open Scope list_scope.

  (* Context *)
  Context {ft:foreign_type}.
  Context {fruntime:foreign_runtime}.
  Context {foreign_ejson_model:Set}.
  Context {fejson:foreign_ejson foreign_ejson_model}.
  Context {foreign_ejson_runtime_op : Set}.
  Context {ftejson:foreign_to_ejson foreign_ejson_model foreign_ejson_runtime_op}.
  Context {frtejson:foreign_to_ejson_runtime}.
  Context {ftowasm:foreign_to_wasm_ast foreign_ejson_runtime_op}.
  Context {fredop:foreign_reduce_op}.
  Context {ftoredop:foreign_to_reduce_op}.
  Context {bm:brand_model}.
  Context {ftyping: foreign_typing}.
  Context {nraenv_logger:optimizer_logger string nraenv}.
  Context {nnrc_logger:optimizer_logger string nnrc}.
  Context {nnrs_imp_expr_logger:optimizer_logger string nnrs_imp_expr}.
  Context {nnrs_imp_stmt_logger:optimizer_logger string nnrs_imp_stmt}.
  Context {nnrs_imp_logger:optimizer_logger string nnrs_imp}.
  Context {imp_data_logger:optimizer_logger string imp_data}.
  Context {imp_ejson_logger:optimizer_logger string (@imp_ejson foreign_ejson_model foreign_ejson_runtime_op)}.
  Context {dnnrc_logger:optimizer_logger string (DNNRCBase.dnnrc_base _ (type_annotation unit) dataframe)}.
  Context {ftojava:foreign_to_java}.
  Context {ftos:foreign_to_scala}.
  Context {ftospark:foreign_to_spark}.
  Context {ftjsast:foreign_ejson_to_ajavascript}.

  Local Instance typed_model : basic_model :=
    mk_basic_model fruntime ft bm ftyping.

  (** What the driver computes from NRAEnv to ImpEJson: four optimizers (on
      NRAEnv, NNRC, NNRSimp and ImpEJson) between the translations. *)
  Definition nraenv_to_imp_ejson_optim (conf:driver_config) (q:nraenv) : imp_ejson :=
    let opc := comp_optim_config conf in
    let q_nraenv := nraenv_optim (get_optim_config L_nraenv opc) q in
    let q_nnrc := nnrc_optim (get_optim_config L_nnrc opc) (nraenv_to_nnrc q_nraenv) in
    let q_nnrs := nnrc_to_nnrs (vars_of_constants_config (comp_constants conf)) q_nnrc in
    let q_nnrs_imp := nnrs_imp_optim (get_optim_config L_nnrs_imp opc) (nnrs_to_nnrs_imp q_nnrs) in
    let q_imp_data := nnrs_imp_to_imp_data (comp_qname_lowercase conf) q_nnrs_imp in
    imp_ejson_optim (imp_data_to_imp_ejson q_imp_data).

  Lemma compile_nraenv_to_imp_ejson_optim_yields_result conf q :
    compile_from_source_target conf L_nraenv L_imp_ejson (Q_nraenv q)
    = Q_imp_ejson (nraenv_to_imp_ejson_optim conf q).
  Proof.
    reflexivity.
  Qed.

  (** One lemma per typed stage: the query keeps its type, and its result on
      constants of the right types. *)
  Lemma nraenv_optim_to_nnrc_typed_correct opc (q:nraenv) {τc:tbindings} {τout:rtype} :
    nraenv_type τc q (Rec Closed nil eq_refl) Unit τout ->
    nnrc_type τc nil (nraenv_to_nnrc (nraenv_optim opc q)) τout
    /\ (forall c, bindings_type (rec_sort c) τc ->
                  nraenv_eval_top brand_relation_brands q c
                  = nnrc_eval_top brand_relation_brands (nraenv_to_nnrc (nraenv_optim opc q)) c).
  Proof.
    intros Ht.
    destruct (nraenv_optim_top_correctness (model:=typed_model) opc q _ _ _ _ Ht) as [Ht' Heval].
    split.
    - apply (tnraenv_to_nnrc_top_correct (m:=typed_model) τc _ Ht').
    - intros c Hc.
      unfold nraenv_to_nnrc.
      rewrite nraenv_to_nnrc_top_correct.
      unfold nraenv_eval_top.
      apply Heval; trivial.
      + constructor.
      + apply dtrec_full; constructor.
  Qed.

  Lemma nnrc_optim_typed_correct opc (q:nnrc) {τc:tbindings} {τout:rtype} :
    nnrc_type τc nil q τout ->
    nnrc_type τc nil (nnrc_optim opc q) τout
    /\ (forall c, bindings_type (rec_sort c) τc ->
                  nnrc_eval_top brand_relation_brands q c
                  = nnrc_eval_top brand_relation_brands (nnrc_optim opc q) c).
  Proof.
    intros Ht.
    destruct (nnrc_optim_top_correctness (model:=typed_model) opc q _ _ _ Ht) as [Ht' Heval].
    split; trivial.
    intros c Hc.
    unfold nnrc_eval_top.
    apply Heval; trivial.
    constructor.
  Qed.

  Lemma nnrc_to_nnrs_imp_typed_correct globals (q:nnrc) {τc:tbindings} {τout:rtype} :
    nnrc_type τc nil q τout ->
    nnrs_imp_type τc (nnrs_to_nnrs_imp (nnrc_to_nnrs globals q)) τout
    /\ (forall c, nnrc_eval_top brand_relation_brands q c
                  = nnrs_imp_eval_top brand_relation_brands c
                                      (nnrs_to_nnrs_imp (nnrc_to_nnrs globals q))).
  Proof.
    intros Ht.
    split.
    - apply (tnnrs_to_nnrs_imp_top_correct_f (m:=typed_model)).
      apply (tnnrc_to_nnrs_correct_fw (m:=typed_model)); trivial.
    - intros c.
      unfold nnrs_to_nnrs_imp, nnrc_to_nnrs.
      rewrite <- nnrs_to_nnrs_imp_top_correct.
      apply nnrc_to_nnrs_top_correct.
  Qed.

  Lemma nnrs_imp_optim_typed_correct opc (q:nnrs_imp) {τc:tbindings} {τout:rtype} :
    nnrs_imp_type τc q τout ->
    nnrs_imp_type τc (nnrs_imp_optim opc q) τout
    /\ (forall c, bindings_type (rec_sort c) τc ->
                  nnrs_imp_eval_top brand_relation_brands c q
                  = nnrs_imp_eval_top brand_relation_brands c (nnrs_imp_optim opc q)).
  Proof.
    intros Ht.
    destruct (nnrs_imp_optim_top_correctness (model:=typed_model) opc q _ _ Ht) as [Ht' Heval].
    split; trivial.
    intros c Hc.
    unfold nnrs_imp_eval_top.
    f_equal.
    apply Heval; trivial.
  Qed.

  (** No type is needed after the last typed optimizer *)
  Lemma nnrs_imp_to_imp_ejson_optim_correct qname (q:nnrs_imp) c :
    nnrs_imp_eval_top brand_relation_brands c q
    = imp_ejson_eval_top brand_relation_brands c
        (imp_ejson_optim (imp_data_to_imp_ejson (nnrs_imp_to_imp_data qname q))).
  Proof.
    rewrite (nnrs_imp_to_imp_data_top_correct brand_relation_brands c qname q).
    rewrite imp_data_to_imp_ejson_correct.
    unfold imp_ejson_eval_top, imp_ejson_optim.
    f_equal.
    apply imp_ejson_optim_top_correct.
  Qed.

  Theorem nraenv_to_imp_ejson_optim_typed_correct conf (q:nraenv) (τc:tbindings) (τout:rtype) :
    nraenv_type τc q (Rec Closed nil eq_refl) Unit τout ->
    forall c, bindings_type (rec_sort c) τc ->
              nraenv_eval_top brand_relation_brands q c
              = imp_ejson_eval_top brand_relation_brands c (nraenv_to_imp_ejson_optim conf q).
  Proof.
    intros Ht c Hc.
    unfold nraenv_to_imp_ejson_optim.
    set (opc := comp_optim_config conf).
    destruct (nraenv_optim_to_nnrc_typed_correct (get_optim_config L_nraenv opc) q Ht)
      as [Ht1 Heval1].
    destruct (nnrc_optim_typed_correct (get_optim_config L_nnrc opc) _ Ht1)
      as [Ht2 Heval2].
    destruct (nnrc_to_nnrs_imp_typed_correct
                (vars_of_constants_config (comp_constants conf)) _ Ht2)
      as [Ht3 Heval3].
    destruct (nnrs_imp_optim_typed_correct (get_optim_config L_nnrs_imp opc) _ Ht3)
      as [_ Heval4].
    rewrite (Heval1 c Hc), (Heval2 c Hc), Heval3, (Heval4 c Hc).
    apply nnrs_imp_to_imp_ejson_optim_correct.
  Qed.

  (** A plan that has a type, compiled by the driver with the optimizers on,
      returns on constants of the right types what the plan returns. *)
  Theorem compile_nraenv_to_imp_ejson_optim_typed_correct
          conf (q:nraenv) (q':imp_ejson) (τc:tbindings) (τout:rtype) :
    q ▷ₓ Unit >=> τout ⊣ τc ; (Rec Closed nil eq_refl) ->
    compile_from_source_target conf L_nraenv L_imp_ejson (Q_nraenv q) = Q_imp_ejson q' ->
    forall c:bindings,
      bindings_type (rec_sort c) τc ->
      nraenv_eval_top brand_relation_brands q c
      = imp_ejson_eval_top brand_relation_brands c q'.
  Proof.
    intros Ht Hcompile c Hc.
    rewrite compile_nraenv_to_imp_ejson_optim_yields_result in Hcompile.
    injection Hcompile as Hq'; subst q'.
    apply (nraenv_to_imp_ejson_optim_typed_correct conf q τc τout Ht c Hc).
  Qed.

End CompTypedCorrectness.
