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

(** * A verified type checker for NRAEnv plans with type annotations

The types of the intermediate results are given as annotations (typically
computed by an unverified tool); the checker validates them against the
typing judgment [nraenv_type]. Types are only checked, never inferred from
the leaves, so that constants and injections may take any type allowed by
the judgment. *)

Require Import Bool.
Require Import String.
Require Import List.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNRAEnvSystem.
Require Import NRAEnv.
Require Import TNRAEnv.
Require Import TcNRAEnvInfer. (* Only for the examples *)

Import ListNotations.
Local Open Scope list_scope.

(** ** Annotations *)

Section Annotation.
  Context {ftype:foreign_type}.

  (** One node per operator of the plan. The list holds the intermediate
  types needed at that node; the sub-annotations are in the order of the
  arguments of the operator. *)
  Inductive tann : Set :=
  | TAnn0 : tann
  | TAnn1 : list rtype₀ -> tann -> tann
  | TAnn2 : list rtype₀ -> tann -> tann -> tann.

End Annotation.

Section TNRAEnvCheck.
  Context {m:basic_model}.

  (** ** Well-formedness of annotation types *)

  Definition lift_wf_rtype (τ:rtype₀) : option rtype :=
    match bool_dec (wf_rtype₀ τ) true with
    | left pf => Some (exist _ τ pf)
    | right _ => None
    end.

  Lemma lift_wf_rtype_proj (τ₀:rtype₀) (τ:rtype) :
    lift_wf_rtype τ₀ = Some τ -> proj1_sig τ = τ₀.
  Proof.
    unfold lift_wf_rtype.
    destruct (bool_dec (wf_rtype₀ τ₀) true); intros H; inversion H; reflexivity.
  Qed.

  (** ** Checking constants *)

  (** Sound, incomplete check of [data_type]: brands, foreign data, open
  records and [Top] are rejected. *)
  Fixpoint data_type_check (d:data) (τ:rtype₀) {struct d} : bool :=
    match d, τ with
    | dunit, Unit₀ => true
    | dnat _, Nat₀ => true
    | dfloat _, Float₀ => true
    | dbool _, Bool₀ => true
    | dstring _, String₀ => true
    | dcoll dl, Coll₀ τ' => forallb (fun x => data_type_check x τ') dl
    | drec dl, Rec₀ Closed rl =>
      (fix drec_check (dl:list (string*data)) (rl:list (string*rtype₀)) : bool :=
         match dl, rl with
         | nil, nil => true
         | (s,d') :: dl', (s',τ') :: rl' =>
           (if string_dec s s' then true else false)
             && data_type_check d' τ'
             && drec_check dl' rl'
         | _, _ => false
         end) dl rl
    | dleft d', Either₀ τl _ => data_type_check d' τl
    | dright d', Either₀ _ τr => data_type_check d' τr
    | _, _ => false
    end.

  Lemma data_type_check_sound (d:data) (τ:rtype) :
    data_type_check d (proj1_sig τ) = true -> data_type d τ.
  Proof.
    destruct τ as [τ pf]; simpl.
    revert τ pf.
    induction d as [ | | | | | dl IHdl | dl IHdl | d IHd | d IHd | | ]
                     using dataInd2;
      intros τ pf H; destruct τ; simpl in H; try discriminate;
        try (destruct k; discriminate).
    - replace (exist _ Unit₀ pf) with Unit by (apply rtype_fequal; reflexivity).
      constructor.
    - replace (exist _ Nat₀ pf) with Nat by (apply rtype_fequal; reflexivity).
      constructor.
    - replace (exist _ Float₀ pf) with Float by (apply rtype_fequal; reflexivity).
      constructor.
    - replace (exist _ Bool₀ pf) with Bool by (apply rtype_fequal; reflexivity).
      constructor.
    - replace (exist _ String₀ pf) with String
        by (apply rtype_fequal; reflexivity).
      constructor.
    - assert (pf' : wf_rtype₀ τ = true) by exact pf.
      replace (exist _ (Coll₀ τ) pf) with (Coll (exist _ τ pf'))
        by (apply rtype_fequal; reflexivity).
      constructor.
      rewrite Forall_forall; intros x inx.
      rewrite forallb_forall in H.
      apply IHdl; auto.
    - destruct k; [discriminate | ].
      destruct (from_Rec₀ srl pf) as [rl [pfs [eqrl eqR]]].
      rewrite <- eqR.
      apply dtrec_full.
      subst srl; clear eqR pf pfs.
      revert rl H IHdl.
      induction dl as [ | [s d] dl IHl]; intros [ | [s' τ'] rl] H IH;
        simpl in H; try discriminate.
      + constructor.
      + apply andb_true_iff in H; destruct H as [H Hrest].
        apply andb_true_iff in H; destruct H as [Hs Hd].
        destruct (string_dec s s'); [ | discriminate].
        constructor.
        * simpl; split; trivial.
          destruct τ' as [τ' pfτ']; simpl in *.
          apply (IH s d); auto.
        * apply IHl; trivial.
          intros x y inx; apply (IH x y); right; trivial.
    - assert (pf' : wf_rtype₀ τ1 = true /\ wf_rtype₀ τ2 = true)
        by (apply andb_true_iff; exact pf).
      destruct pf' as [pf1 pf2].
      replace (exist _ (Either₀ τ1 τ2) pf)
        with (Either (exist _ τ1 pf1) (exist _ τ2 pf2))
        by (apply rtype_fequal; reflexivity).
      constructor; apply IHd; assumption.
    - assert (pf' : wf_rtype₀ τ1 = true /\ wf_rtype₀ τ2 = true)
        by (apply andb_true_iff; exact pf).
      destruct pf' as [pf1 pf2].
      replace (exist _ (Either₀ τ1 τ2) pf)
        with (Either (exist _ τ1 pf1) (exist _ τ2 pf2))
        by (apply rtype_fequal; reflexivity).
      constructor; apply IHd; assumption.
  Qed.

  (** ** Checking operators *)

  (** [OpLeft] and [OpRight] leave one side of the [Either] free, which type
  inference cannot express. The other operators have at most one result type
  for a given argument type, computed by inference. *)
  Definition unary_op_check (u:unary_op) (τ₁ τout:rtype) : bool :=
    match u with
    | OpLeft =>
      match tuneither τout with
      | Some (τl, _) => if τl == τ₁ then true else false
      | None => false
      end
    | OpRight =>
      match tuneither τout with
      | Some (_, τr) => if τr == τ₁ then true else false
      | None => false
      end
    | _ =>
      match infer_unary_op_type u τ₁ with
      | Some τ => if τ == τout then true else false
      | None => false
      end
    end.

  Lemma tuneither_correct (τ τl τr:rtype) :
    tuneither τ = Some (τl, τr) -> τ = Either τl τr.
  Proof.
    destruct τ as [τ pf].
    destruct τ; simpl; intros H; inversion H; subst.
    apply rtype_fequal; reflexivity.
  Qed.

  Lemma unary_op_check_sound (u:unary_op) (τ₁ τout:rtype) :
    unary_op_check u τ₁ τout = true -> unary_op_type u τ₁ τout.
  Proof.
    assert (inf : forall u,
               match infer_unary_op_type u τ₁ with
               | Some τ => if τ == τout then true else false
               | None => false
               end = true -> unary_op_type u τ₁ τout).
    { intros u' H.
      case_eq (infer_unary_op_type u' τ₁);
        [intros τ eqτ | intros eqτ]; rewrite eqτ in H; [ | discriminate].
      destruct (τ == τout) as [e| ]; [ | discriminate].
      rewrite <- e.
      apply infer_unary_op_type_correct; trivial. }
    destruct u; simpl unary_op_check; intros H; try (apply inf; exact H).
    - case_eq (tuneither τout);
        [intros [τl τr] eqτ | intros eqτ]; rewrite eqτ in H; [ | discriminate].
      destruct (τl == τ₁) as [e| ]; [ | discriminate].
      apply tuneither_correct in eqτ; subst τout.
      rewrite e.
      constructor.
    - case_eq (tuneither τout);
        [intros [τl τr] eqτ | intros eqτ]; rewrite eqτ in H; [ | discriminate].
      destruct (τr == τ₁) as [e| ]; [ | discriminate].
      apply tuneither_correct in eqτ; subst τout.
      rewrite e.
      constructor.
  Qed.

  Definition binary_op_check (b:binary_op) (τ₁ τ₂ τout:rtype) : bool :=
    match infer_binary_op_type b τ₁ τ₂ with
    | Some τ => if τ == τout then true else false
    | None => false
    end.

  Lemma binary_op_check_sound (b:binary_op) (τ₁ τ₂ τout:rtype) :
    binary_op_check b τ₁ τ₂ τout = true -> binary_op_type b τ₁ τ₂ τout.
  Proof.
    unfold binary_op_check; intros H.
    case_eq (infer_binary_op_type b τ₁ τ₂);
      [intros τ eqτ | intros eqτ]; rewrite eqτ in H; [ | discriminate].
    destruct (τ == τout) as [e| ]; [ | discriminate].
    rewrite <- e.
    apply infer_binary_op_type_correct; trivial.
  Qed.

  (** The record type of the elements of a collection of closed records *)
  Definition tuncoll_closed_rec (τ:rtype) : option (list (string*rtype)) :=
    match tuncoll τ with
    | Some τr =>
      match tunrec τr with
      | Some (Closed, τl) => Some τl
      | _ => None
      end
    | None => None
    end.

  Lemma tuncoll_closed_rec_correct (τ:rtype) (τl:list (string*rtype)) :
    tuncoll_closed_rec τ = Some τl ->
    exists pf, τ = Coll (Rec Closed τl pf).
  Proof.
    unfold tuncoll_closed_rec; intros H.
    case_eq (tuncoll τ);
      [intros τr eqc | intros eqc]; rewrite eqc in H; [ | discriminate].
    case_eq (tunrec τr);
      [intros [k l] eqr | intros eqr]; rewrite eqr in H; [ | discriminate].
    destruct k; inversion H; subst.
    apply tuncoll_correct in eqc.
    apply tunrec_correct in eqr; destruct eqr as [pf eqr].
    exists pf; subst; reflexivity.
  Qed.

  (** ** The checker *)

  Fixpoint nraenv_check (τc:tbindings) (a:tann) (e:nraenv)
           (τenv τin τout:rtype) {struct e} : bool :=
    match e, a with
    | NRAEnvGetConstant s, TAnn0 =>
      match tdot τc s with
      | Some τ => if τ == τout then true else false
      | None => false
      end
    | NRAEnvID, TAnn0 => if τin == τout then true else false
    | NRAEnvEnv, TAnn0 => if τenv == τout then true else false
    | NRAEnvConst d, TAnn0 =>
      data_type_check (normalize_data brand_relation_brands d) (proj1_sig τout)
    | NRAEnvUnop u e1, TAnn1 [τ1] a1 =>
      match lift_wf_rtype τ1 with
      | Some τ₁ =>
        nraenv_check τc a1 e1 τenv τin τ₁
        && unary_op_check u τ₁ τout
      | None => false
      end
    | NRAEnvBinop b e1 e2, TAnn2 [τ1; τ2] a1 a2 =>
      match lift_wf_rtype τ1, lift_wf_rtype τ2 with
      | Some τ₁, Some τ₂ =>
        nraenv_check τc a1 e1 τenv τin τ₁
        && nraenv_check τc a2 e2 τenv τin τ₂
        && binary_op_check b τ₁ τ₂ τout
      | _, _ => false
      end
    | NRAEnvApp e1 e2, TAnn2 [τmid] a1 a2 =>
      match lift_wf_rtype τmid with
      | Some τ₁ =>
        nraenv_check τc a2 e2 τenv τin τ₁
        && nraenv_check τc a1 e1 τenv τ₁ τout
      | None => false
      end
    | NRAEnvAppEnv e1 e2, TAnn2 [τmid] a1 a2 =>
      match lift_wf_rtype τmid with
      | Some τenv' =>
        nraenv_check τc a2 e2 τenv τin τenv'
        && nraenv_check τc a1 e1 τenv' τin τout
      | None => false
      end
    | NRAEnvMap e1 e2, TAnn2 [τe] a1 a2 =>
      match lift_wf_rtype τe, tuncoll τout with
      | Some τ₁, Some τ₂ =>
        nraenv_check τc a1 e1 τenv τ₁ τ₂
        && nraenv_check τc a2 e2 τenv τin (Coll τ₁)
      | _, _ => false
      end
    | NRAEnvSelect e1 e2, TAnn2 [] a1 a2 =>
      match tuncoll τout with
      | Some τ =>
        nraenv_check τc a1 e1 τenv τ Bool
        && nraenv_check τc a2 e2 τenv τin (Coll τ)
      | None => false
      end
    | NRAEnvEither e1 e2, TAnn2 [] a1 a2 =>
      match tuneither τin with
      | Some (τl, τr) =>
        nraenv_check τc a1 e1 τenv τl τout
        && nraenv_check τc a2 e2 τenv τr τout
      | None => false
      end
    | NRAEnvProduct e1 e2, TAnn2 [τ1; τ2] a1 a2 =>
      match lift_wf_rtype τ1, lift_wf_rtype τ2 with
      | Some τ₁, Some τ₂ =>
        match tuncoll_closed_rec τ₁, tuncoll_closed_rec τ₂ with
        | Some l1, Some l2 =>
          nraenv_check τc a1 e1 τenv τin τ₁
          && nraenv_check τc a2 e2 τenv τin τ₂
          && (if Coll (Rec Closed (rec_concat_sort l1 l2) rec_sort_pf) == τout
              then true else false)
        | _, _ => false
        end
      | _, _ => false
      end
    | NRAEnvGroupBy g sl e1, TAnn1 [τ1] a1 =>
      match lift_wf_rtype τ1 with
      | Some τ₁ =>
        match tuncoll τ₁ with
        | Some τr =>
          match tunrec τr with
          | Some (k, τl) =>
            match bool_dec (is_list_sorted ODT_lt_dec (domain τl)) true with
            | left pf =>
              (if sublist_dec sl (domain τl) then true else false)
              && nraenv_check τc a1 e1 τenv τin τ₁
              && (if GroupBy_type g sl k τl pf == τout then true else false)
            | right _ => false
            end
          | None => false
          end
        | None => false
        end
      | None => false
      end
    | _, _ => false
    end.

  (** ** Soundness *)

  Theorem nraenv_check_sound τc a e τenv τin τout :
    nraenv_check τc a e τenv τin τout = true ->
    nraenv_type τc e τenv τin τout.
  Proof.
    revert a τenv τin τout.
    induction e; intros a τenv τin τout H;
      destruct a as [ | [ | τ1 [ | τ2 [ | ? ?]]] a1
                    | [ | τ1 [ | τ2 [ | ? ?]]] a1 a2 ];
      simpl in H; try discriminate;
        unfold nraenv_type; simpl.
    - (* NRAEnvGetConstant *)
      constructor.
      destruct (tdot τc s) as [τ| ]; [ | discriminate].
      destruct (τ == τout) as [eq1| ]; [ | discriminate].
      rewrite eq1; reflexivity.
    - (* NRAEnvID *)
      destruct (τin == τout) as [eq1| ]; [ | discriminate].
      rewrite eq1; constructor.
    - (* NRAEnvConst *)
      constructor.
      apply data_type_check_sound; assumption.
    - (* NRAEnvBinop *)
      destruct (lift_wf_rtype τ1) as [τ₁| ]; [ | discriminate].
      destruct (lift_wf_rtype τ2) as [τ₂| ]; [ | discriminate].
      apply andb_true_iff in H; destruct H as [H Hop].
      apply andb_true_iff in H; destruct H as [H1 H2].
      apply (@type_cNRAEnvBinop m τc τenv τin τ₁ τ₂ τout).
      + apply binary_op_check_sound; assumption.
      + apply (IHe1 _ _ _ _ H1).
      + apply (IHe2 _ _ _ _ H2).
    - (* NRAEnvUnop *)
      destruct (lift_wf_rtype τ1) as [τ₁| ]; [ | discriminate].
      apply andb_true_iff in H; destruct H as [H1 Hop].
      apply (@type_cNRAEnvUnop m τc τenv τin τ₁ τout).
      + apply unary_op_check_sound; assumption.
      + apply (IHe _ _ _ _ H1).
    - (* NRAEnvMap *)
      destruct (lift_wf_rtype τ1) as [τ₁| ]; [ | discriminate].
      case_eq (tuncoll τout);
        [intros τ₂ eqc | intros eqc]; rewrite eqc in H; [ | discriminate].
      apply tuncoll_correct in eqc; subst τout.
      apply andb_true_iff in H; destruct H as [H1 H2].
      apply (@type_cNRAEnvMap m τc τenv τin τ₁ τ₂).
      + apply (IHe1 _ _ _ _ H1).
      + apply (IHe2 _ _ _ _ H2).
    - (* NRAEnvProduct *)
      destruct (lift_wf_rtype τ1) as [τ₁| ]; [ | discriminate].
      destruct (lift_wf_rtype τ2) as [τ₂| ]; [ | discriminate].
      case_eq (tuncoll_closed_rec τ₁);
        [intros l1 eq1 | intros eq1]; rewrite eq1 in H; [ | discriminate].
      case_eq (tuncoll_closed_rec τ₂);
        [intros l2 eq2 | intros eq2]; rewrite eq2 in H; [ | discriminate].
      apply andb_true_iff in H; destruct H as [H Hout].
      apply andb_true_iff in H; destruct H as [H1 H2].
      destruct (tuncoll_closed_rec_correct _ _ eq1) as [pf1 eqτ1].
      destruct (tuncoll_closed_rec_correct _ _ eq2) as [pf2 eqτ2].
      destruct (Coll (Rec Closed (rec_concat_sort l1 l2) rec_sort_pf) == τout)
        as [eqo| ]; [ | discriminate].
      rewrite <- eqo.
      apply (@type_cNRAEnvProduct m τc τenv τin l1 l2
                                  (rec_concat_sort l1 l2) _ _ pf1 pf2).
      + rewrite <- eqτ1; apply (IHe1 _ _ _ _ H1).
      + rewrite <- eqτ2; apply (IHe2 _ _ _ _ H2).
      + reflexivity.
    - (* NRAEnvSelect *)
      case_eq (tuncoll τout);
        [intros τ eqc | intros eqc]; rewrite eqc in H; [ | discriminate].
      apply tuncoll_correct in eqc; subst τout.
      apply andb_true_iff in H; destruct H as [H1 H2].
      apply type_cNRAEnvSelect.
      + apply (IHe1 _ _ _ _ H1).
      + apply (IHe2 _ _ _ _ H2).
    - (* NRAEnvEither *)
      case_eq (tuneither τin);
        [intros [τl τr] eqc | intros eqc]; rewrite eqc in H; [ | discriminate].
      apply tuneither_correct in eqc; subst τin.
      apply andb_true_iff in H; destruct H as [H1 H2].
      apply type_cNRAEnvEither.
      + apply (IHe1 _ _ _ _ H1).
      + apply (IHe2 _ _ _ _ H2).
    - (* NRAEnvApp *)
      destruct (lift_wf_rtype τ1) as [τ₁| ]; [ | discriminate].
      apply andb_true_iff in H; destruct H as [H2 H1].
      apply (@type_cNRAEnvApp m τc τenv τin τ₁ τout).
      + apply (IHe2 _ _ _ _ H2).
      + apply (IHe1 _ _ _ _ H1).
    - (* NRAEnvEnv *)
      destruct (τenv == τout) as [eq1| ]; [ | discriminate].
      rewrite eq1; constructor.
    - (* NRAEnvAppEnv *)
      destruct (lift_wf_rtype τ1) as [τenv'| ]; [ | discriminate].
      apply andb_true_iff in H; destruct H as [H2 H1].
      apply (@type_cNRAEnvAppEnv m τc τenv τenv' τin τout).
      + apply (IHe2 _ _ _ _ H2).
      + apply (IHe1 _ _ _ _ H1).
    - (* NRAEnvGroupBy *)
      destruct (lift_wf_rtype τ1) as [τ₁| ]; [ | discriminate].
      case_eq (tuncoll τ₁);
        [intros τr eqc | intros eqc]; rewrite eqc in H; [ | discriminate].
      case_eq (tunrec τr);
        [intros [k τl] eqr | intros eqr]; rewrite eqr in H; [ | discriminate].
      match type of H with
      | match ?d with _ => _ end = _ => destruct d as [pf| ]; [ | discriminate]
      end.
      apply andb_true_iff in H; destruct H as [H Hout].
      apply andb_true_iff in H; destruct H as [Hsub H1].
      destruct (sublist_dec l (domain τl)) as [subl| ]; [ | discriminate].
      destruct (GroupBy_type s l k τl pf == τout) as [eqo| ]; [ | discriminate].
      rewrite <- eqo.
      apply (type_NRAEnvGroupBy τc τenv τin s l e subl).
      apply tuncoll_correct in eqc.
      apply tunrec_correct in eqr; destruct eqr as [pf' eqr].
      rewrite (Rec_pr_irrel k τl pf pf'), <- eqr, <- eqc.
      apply (IHe _ _ _ _ H1).
  Qed.

  (** ** Entry point on raw types *)

  Definition nraenv_check_top (τc:tbindings) (a:tann) (e:nraenv)
             (τenv τin τout:rtype₀) : bool :=
    match lift_wf_rtype τenv, lift_wf_rtype τin, lift_wf_rtype τout with
    | Some τenv', Some τin', Some τout' =>
      nraenv_check τc a e τenv' τin' τout'
    | _, _, _ => false
    end.

  Corollary nraenv_check_top_sound τc a e (τenv τin τout:rtype₀) :
    nraenv_check_top τc a e τenv τin τout = true ->
    exists (pfenv:wf_rtype₀ τenv = true)
           (pfin:wf_rtype₀ τin = true)
           (pfout:wf_rtype₀ τout = true),
      nraenv_type τc e (exist _ τenv pfenv) (exist _ τin pfin)
                  (exist _ τout pfout).
  Proof.
    unfold nraenv_check_top, lift_wf_rtype.
    destruct (bool_dec (wf_rtype₀ τenv) true) as [pfenv| ]; [ | discriminate].
    destruct (bool_dec (wf_rtype₀ τin) true) as [pfin| ]; [ | discriminate].
    destruct (bool_dec (wf_rtype₀ τout) true) as [pfout| ]; [ | discriminate].
    intros H.
    exists pfenv, pfin, pfout.
    apply (nraenv_check_sound _ _ _ _ _ _ H).
  Qed.

  (** ** Entry point with the constants' types raw too

      Extraction erases the well-formedness proofs inside [rtype], so a
      caller outside Rocq could pass ill-formed constant types to
      [nraenv_check_top]; this variant checks them as well. *)

  Fixpoint lift_wf_bindings (l:list (string*rtype₀)) : option tbindings :=
    match l with
    | nil => Some nil
    | (s, τ) :: l' =>
      match lift_wf_rtype τ, lift_wf_bindings l' with
      | Some τ', Some l'' => Some ((s, τ') :: l'')
      | _, _ => None
      end
    end.

  Lemma lift_wf_bindings_proj (l:list (string*rtype₀)) (τc:tbindings) :
    lift_wf_bindings l = Some τc ->
    map (fun p => (fst p, proj1_sig (snd p))) τc = l.
  Proof.
    revert τc; induction l as [| [s τ] l' IH]; simpl; intros τc H.
    - inversion H; reflexivity.
    - destruct (lift_wf_rtype τ) as [τ' | ] eqn:Hτ; [| discriminate].
      destruct (lift_wf_bindings l') as [l'' | ]; [| discriminate].
      inversion H; subst; simpl.
      rewrite (lift_wf_rtype_proj _ _ Hτ), (IH l'' eq_refl); reflexivity.
  Qed.

  Definition nraenv_check_top_raw (τc₀:list (string*rtype₀)) (a:tann) (e:nraenv)
             (τenv τin τout:rtype₀) : bool :=
    match lift_wf_bindings τc₀ with
    | Some τc => nraenv_check_top τc a e τenv τin τout
    | None => false
    end.

  Corollary nraenv_check_top_raw_sound τc₀ a e (τenv τin τout:rtype₀) :
    nraenv_check_top_raw τc₀ a e τenv τin τout = true ->
    exists (τc:tbindings),
      map (fun p => (fst p, proj1_sig (snd p))) τc = τc₀ /\
      exists (pfenv:wf_rtype₀ τenv = true)
             (pfin:wf_rtype₀ τin = true)
             (pfout:wf_rtype₀ τout = true),
        nraenv_type τc e (exist _ τenv pfenv) (exist _ τin pfin)
                    (exist _ τout pfout).
  Proof.
    unfold nraenv_check_top_raw.
    destruct (lift_wf_bindings τc₀) as [τc | ] eqn:Hc; [| discriminate].
    intros H; exists τc; split.
    - apply lift_wf_bindings_proj; assumption.
    - exact (nraenv_check_top_sound _ _ _ _ _ _ H).
  Qed.

  (** ** Examples *)

  Section examples.
    Local Open Scope string_scope.

    (** [either (left ID) (const (right unit))]: inference gives the two
    branches the types [Either Nat ⊥] and [Either ⊥ Unit] and fails. *)
    Let plan_either : nraenv :=
      NRAEnvEither (NRAEnvUnop OpLeft NRAEnvID) (NRAEnvConst (dright dunit)).

    Let ann_either : tann := TAnn2 [] (TAnn1 [Nat₀] TAnn0) TAnn0.

    Example infer_rejects_either :
      infer_nraenv_core_type [] (nraenv_to_nraenv_core plan_either)
                             Unit (Either Nat Unit) = None.
    Proof. reflexivity. Qed.

    Example check_accepts_either :
      nraenv_check_top [] ann_either plan_either
                       Unit₀ (Either₀ Nat₀ Unit₀) (Either₀ Nat₀ Unit₀) = true.
    Proof. reflexivity. Qed.

    Example check_rejects_either :
      nraenv_check_top [] ann_either plan_either
                       Unit₀ (Either₀ Nat₀ Unit₀) (Either₀ Unit₀ Unit₀) = false.
    Proof. reflexivity. Qed.

    (** Record operators: access, product and group-by all compute. *)
    Let τab : rtype₀ := Coll₀ (Rec₀ Closed [("a", Nat₀); ("b", Nat₀)]).

    Example check_accepts_dot :
      nraenv_check_top
        [] (TAnn1 [Rec₀ Closed [("a", Nat₀)]] TAnn0)
        (NRAEnvUnop (OpDot "a") NRAEnvID)
        Unit₀ (Rec₀ Closed [("a", Nat₀)]) Nat₀ = true.
    Proof. reflexivity. Qed.

    Example check_accepts_product :
      nraenv_check_top
        [] (TAnn2 [Coll₀ (Rec₀ Closed [("a", Nat₀)]);
                   Coll₀ (Rec₀ Closed [("b", Nat₀)])] TAnn0 TAnn0)
        (NRAEnvProduct
           (NRAEnvConst (dcoll [drec [("a", dnat (BinInt.Z.of_nat 1))]]))
           (NRAEnvConst (dcoll [drec [("b", dnat (BinInt.Z.of_nat 2))]])))
        Unit₀ Unit₀ τab = true.
    Proof. reflexivity. Qed.

    Example check_accepts_groupby :
      nraenv_check_top
        [] (TAnn1 [τab] TAnn0) (NRAEnvGroupBy "g" ["a"] NRAEnvID)
        Unit₀ τab
        (Coll₀ (Rec₀ Closed [("a", Nat₀); ("g", τab)])) = true.
    Proof. reflexivity. Qed.

  End examples.

End TNRAEnvCheck.
