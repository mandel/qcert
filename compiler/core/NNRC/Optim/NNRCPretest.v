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

(** A flattened loop whose body can only produce something if a condition
    holds that does not depend on the loop variable is tested first:

    flatten { b | y in u }   ~>   if p then flatten { b | y in u } else {}

    where [p] is computed from [b] and is false only if every iteration
    gives the empty bag. The condition may be deep in [b], below lets, null
    tests, other tests and other flattened loops.

    The step is applied to a loop, and guards the next loops down the lets and
    guards of its body whose condition depends on the scope of that loop. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Morphisms.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import TNNRCEq.

Section NNRCPretest.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** No free variable of [e] is in [dep]. *)
    Definition pretest_indep (dep:list var) (e:nnrc) : bool :=
      forallb (fun v => if in_dec string_dec v dep then false else true)
              (nnrc_free_vars e).

    Definition pretest_empty (e:nnrc) : bool :=
      match e with
      | NNRCConst (dcoll nil) => true
      | _ => false
      end.

    (** A consequence of the condition [c] that does not depend on [dep];
        [None]: nothing better than true. *)
    Fixpoint pretest_weaken (dep:list var) (c:nnrc) : option nnrc :=
      if pretest_indep dep c then Some c else
        match c with
        | NNRCBinop OpAnd c1 c2 =>
          match pretest_weaken dep c1, pretest_weaken dep c2 with
          | Some w1, Some w2 => Some (NNRCBinop OpAnd w1 w2)
          | Some w, None | None, Some w => Some w
          | None, None => None
          end
        | NNRCBinop OpOr c1 c2 =>
          match pretest_weaken dep c1, pretest_weaken dep c2 with
          | Some w1, Some w2 => Some (NNRCBinop OpOr w1 w2)
          | _, _ => None
          end
        | _ => None
        end.

    (** A chain of lookups, one of them on a constant: a selection, which may
        well be empty, so that testing it is worth its cost. *)
    Fixpoint pretest_selective (s:nnrc) : bool :=
      match s with
      | NNRCBinop (OpBagLookup _) s1 v =>
        match v with
        | NNRCConst _ | NNRCUnop OpLeft (NNRCConst _) => true
        | _ => pretest_selective s1
        end
      | _ => false
      end.

    (** A boolean expression that does not depend on [dep] and is false only
        if [b] is the empty bag; [None]: nothing better than true. *)
    Fixpoint pretest_walk (dep:list var) (b:nnrc) : option nnrc :=
      match b with
      | NNRCIf c b1 b2 =>
        if pretest_empty b2 then
          match pretest_weaken dep c, pretest_walk dep b1 with
          | Some w, Some p => Some (NNRCIf w p (NNRCConst (dbool false)))
          | Some w, None => Some w
          | None, r => r
          end
        else if pretest_empty b1
        (* the negation of [c] is not tested: a weaker condition is still
           necessary *)
        then pretest_walk dep b2
        else None
      | NNRCLet x e b1 =>
        if pretest_indep dep e
        then lift (NNRCLet x e) (pretest_walk (remove string_dec x dep) b1)
        else pretest_walk (x::dep) b1
      | NNRCEither e xl b1 xr b2 =>
        if pretest_empty b2 then
          if pretest_indep dep e
          then lift (fun p => NNRCEither e xl p xr (NNRCConst (dbool false)))
                    (pretest_walk (remove string_dec xl dep) b1)
          else pretest_walk (xl::dep) b1
        else if pretest_empty b1
        then
          if pretest_indep dep e
          then lift (fun p => NNRCEither e xl (NNRCConst (dbool false)) xr p)
                    (pretest_walk (remove string_dec xr dep) b2)
          else pretest_walk (xr::dep) b2
        else None
      | NNRCUnop OpFlatten (NNRCFor m s b1) =>
        if pretest_indep dep s
        then match pretest_walk (remove string_dec m dep) b1 with
             | Some p =>
               Some (NNRCBinop
                       OpLt (NNRCConst (dnat 0%Z))
                       (NNRCUnop
                          OpCount
                          (NNRCUnop
                             OpFlatten
                             (NNRCFor m s
                                      (NNRCIf p (NNRCUnop OpBag (NNRCConst dunit))
                                              (NNRCConst (dcoll nil)))))))
             | None =>
               if pretest_selective s
               then Some (NNRCBinop OpLt (NNRCConst (dnat 0%Z))
                                    (NNRCUnop OpCount s))
               else None
             end
        else pretest_walk (m::dep) b1
      | _ => None
      end.

    (** The loop, tested first. *)
    Definition pretest_guard (c:nnrc) : nnrc :=
      match c with
      | NNRCUnop OpFlatten (NNRCFor y u b) =>
        match pretest_walk (y::nil) b with
        | Some p => NNRCIf p c (NNRCConst (dcoll nil))
        | None => c
        end
      | _ => c
      end.

    (** The conditions that do not mention [x]. *)
    Definition pretest_forget (x:var) (known:list nnrc) : list nnrc :=
      filter (fun c => if in_dec string_dec x (nnrc_free_vars c)
                    then false else true) known.

    (** [b] is in the body of a loop; [scope]: the variables bound since that
        loop, its own included; [known]: the conditions tested on the way. The
        next loop down the lets and guards of [b] is guarded if its condition
        depends on the scope (otherwise the condition belongs outside of the
        loop around) and is not tested already. *)
    Fixpoint pretest_place (scope:list var) (known:list nnrc) (b:nnrc) : nnrc :=
      match b with
      | NNRCIf c b1 b2 =>
        if pretest_empty b2
        then NNRCIf c (pretest_place scope (c::known) b1) b2
        else if pretest_empty b1
        then NNRCIf c b1 (pretest_place scope known b2)
        else b
      | NNRCLet x e b1 =>
        NNRCLet x e (pretest_place (x::scope) (pretest_forget x known) b1)
      | NNRCEither e xl b1 xr b2 =>
        if pretest_empty b2
        then NNRCEither e xl
                        (pretest_place (xl::scope) (pretest_forget xl known) b1)
                        xr b2
        else if pretest_empty b1
        then NNRCEither e xl b1 xr
                        (pretest_place (xr::scope) (pretest_forget xr known) b2)
        else b
      | NNRCUnop OpFlatten (NNRCFor m s b1) =>
        match pretest_walk (m::nil) b1 with
        | Some p =>
          if pretest_indep scope p
             || existsb (fun c => if nnrc_eqdec p c then true else false) known
          then b
          else NNRCIf p b (NNRCConst (dcoll nil))
        | None => b
        end
      | _ => b
      end.

    Definition tfor_pretest_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCUnop OpFlatten (NNRCFor y u b) =>
        NNRCUnop OpFlatten (NNRCFor y u (pretest_place (y::nil) nil b))
      | _ => e
      end.

    (** The number of sub-expressions that the step would still change: a cost
        that the step decreases. *)
    Fixpoint nnrc_pretest_cost (e:nnrc) : nat :=
      (if nnrc_eqdec (tfor_pretest_fun e) e then 0 else 1)
      + match e with
        | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ => 0
        | NNRCUnop _ e1 => nnrc_pretest_cost e1
        | NNRCBinop _ e1 e2 => nnrc_pretest_cost e1 + nnrc_pretest_cost e2
        | NNRCLet _ e1 e2 | NNRCFor _ e1 e2 =>
          nnrc_pretest_cost e1 + nnrc_pretest_cost e2
        | NNRCIf e1 e2 e3 =>
          nnrc_pretest_cost e1 + nnrc_pretest_cost e2 + nnrc_pretest_cost e3
        | NNRCEither e0 _ e1 _ e2 =>
          nnrc_pretest_cost e0 + nnrc_pretest_cost e1 + nnrc_pretest_cost e2
        | NNRCGroupBy _ _ e1 => nnrc_pretest_cost e1
        end.

  End rewrite.

  (** ** Applying the step again changes nothing *)
  Section idempotence.
    Context {fruntime:foreign_runtime}.

    Lemma pretest_empty_place scope known b :
      pretest_empty (pretest_place scope known b) = pretest_empty b.
    Proof.
      destruct b; try reflexivity; simpl.
      - destruct u; try reflexivity.
        destruct b; try reflexivity.
        destruct (pretest_walk (v :: nil) b2); trivial.
        match goal with |- context [if ?t then _ else _] => destruct t end;
          reflexivity.
      - destruct (pretest_empty b3); [reflexivity| ].
        destruct (pretest_empty b2); reflexivity.
      - destruct (pretest_empty b3); [reflexivity| ].
        destruct (pretest_empty b2); reflexivity.
    Qed.

    Lemma pretest_place_idempotent scope known b :
      pretest_place scope known (pretest_place scope known b)
      = pretest_place scope known b.
    Proof.
      revert scope known.
      induction b; intros scope known; try reflexivity.
      - destruct u; try reflexivity.
        destruct b; try reflexivity.
        simpl.
        case_eq (pretest_walk (v :: nil) b2); [intros p wk | intros wk].
        + case_eq (pretest_indep scope p
                   || existsb (fun c => if nnrc_eqdec p c then true else false) known)%bool;
            intros test.
          * simpl; rewrite wk, test; reflexivity.
          * simpl; rewrite wk.
            destruct (nnrc_eqdec p p) as [_|neq]; [|elim neq; reflexivity].
            simpl; rewrite Bool.orb_true_r; reflexivity.
        + simpl; rewrite wk; reflexivity.
      - simpl; rewrite IHb2; reflexivity.
      - simpl.
        case_eq (pretest_empty b3); intros emp.
        + simpl; rewrite emp, IHb2; reflexivity.
        + case_eq (pretest_empty b2); intros emp2; simpl.
          * rewrite pretest_empty_place, emp, emp2, IHb3; reflexivity.
          * rewrite emp, emp2; reflexivity.
      - simpl.
        case_eq (pretest_empty b3); intros emp.
        + simpl; rewrite emp, IHb2; reflexivity.
        + case_eq (pretest_empty b2); intros emp2; simpl.
          * rewrite pretest_empty_place, emp, emp2, IHb3; reflexivity.
          * rewrite emp, emp2; reflexivity.
    Qed.

    Lemma tfor_pretest_fun_idempotent e :
      tfor_pretest_fun (tfor_pretest_fun e) = tfor_pretest_fun e.
    Proof.
      destruct e; try reflexivity.
      destruct u; try reflexivity.
      destruct e; try reflexivity.
      simpl; rewrite pretest_place_idempotent; reflexivity.
    Qed.

  End idempotence.

  (** ** Correctness *)
  Local Ltac pretest_coll :=
    rtype_equalizer; subst;
    repeat match goal with
           | [H:proj1_sig _ = Coll₀ (proj1_sig _) |- _] =>
             apply Coll_right_inv in H; subst
           end.

  Section typed_walk.
    Context {m:basic_model}.

    Definition pretest_agree {A} (dep:list var) (l1 l2:list (var*A)) : Prop :=
      forall v, ~ In v dep -> lookup equiv_dec l1 v = lookup equiv_dec l2 v.

    Lemma pretest_agree_remove {A} dep x (a:A) l1 l2 :
      pretest_agree dep l1 l2 ->
      pretest_agree (remove string_dec x dep) ((x,a)::l1) ((x,a)::l2).
    Proof.
      intros ag v nin; simpl.
      destruct (equiv_dec v x) as [eqq|neq]; trivial.
      apply ag; intros inn; apply nin.
      apply in_in_remove; trivial.
    Qed.

    Lemma pretest_agree_add {A} dep x (a:A) l1 l2 :
      pretest_agree dep l1 l2 ->
      pretest_agree (x::dep) ((x,a)::l1) l2.
    Proof.
      intros ag v nin; simpl in *.
      destruct (equiv_dec v x) as [eqq|neq].
      - elim nin; left; symmetry; apply eqq.
      - apply ag; tauto.
    Qed.

    Lemma pretest_agree_outer {A} x (a:A) l :
      pretest_agree (x::nil) ((x,a)::l) l.
    Proof.
      apply pretest_agree_add.
      intros v _; reflexivity.
    Qed.

    Lemma pretest_indep_agree {A} dep e (l1 l2:list (var*A)) :
      pretest_indep dep e = true ->
      pretest_agree dep l1 l2 ->
      lookup_equiv_on (nnrc_free_vars (nnrc_to_nnrc_base e)) l1 l2.
    Proof.
      unfold pretest_indep; rewrite forallb_forall.
      intros ind ag v inn.
      rewrite <- nnrc_to_nnrc_base_free_vars_same in inn.
      apply ag.
      specialize (ind v inn).
      destruct (in_dec string_dec v dep) as [|nin]; [discriminate|exact nin].
    Qed.

    Lemma pretest_lookup_equiv_on_bind {B} fv x (b:B) l1 l2 :
      lookup_equiv_on (remove string_eqdec x fv) l1 l2 ->
      lookup_equiv_on fv ((x,b)::l1) ((x,b)::l2).
    Proof.
      intros eqq v inn; simpl.
      destruct (string_eqdec v x) as [e|neq]; trivial.
      apply eqq.
      apply in_in_remove; trivial.
    Qed.

    Lemma pretest_core_type_free_vars τc τ1 τ2 e τ :
      lookup_equiv_on (nnrc_free_vars e) τ1 τ2 ->
      nnrc_core_type τc τ1 e τ ->
      nnrc_core_type τc τ2 e τ.
    Proof.
      intros eqq typ.
      revert τ2 eqq.
      induction typ; simpl; intros τ2' eqq;
        repeat match goal with
               | [H:lookup_equiv_on (_ ++ _) _ _ |- _ ] =>
                 apply lookup_equiv_on_dom_app in H; destruct H
               end.
      - constructor; trivial.
      - constructor. rewrite <- eqq; simpl; auto.
      - constructor; trivial.
      - econstructor; eauto.
      - econstructor; eauto.
      - econstructor; eauto.
        apply IHtyp2.
        apply pretest_lookup_equiv_on_bind; trivial.
      - econstructor; eauto.
        apply IHtyp2.
        apply pretest_lookup_equiv_on_bind; trivial.
      - econstructor; eauto.
      - econstructor; eauto.
        + apply IHtyp2. apply pretest_lookup_equiv_on_bind; trivial.
        + apply IHtyp3. apply pretest_lookup_equiv_on_bind; trivial.
    Qed.

    Context (τc:tbindings).

    Lemma pretest_indep_type dep e (τi τo:tbindings) τ :
      pretest_indep dep e = true ->
      pretest_agree dep τi τo ->
      nnrc_core_type τc τi (nnrc_to_nnrc_base e) τ ->
      nnrc_core_type τc τo (nnrc_to_nnrc_base e) τ.
    Proof.
      intros ind ag.
      apply pretest_core_type_free_vars.
      eapply pretest_indep_agree; eauto.
    Qed.

    Lemma pretest_indep_eval cenv dep e (σi σo:bindings) :
      pretest_indep dep e = true ->
      pretest_agree dep σi σo ->
      nnrc_core_eval brand_relation_brands cenv σi (nnrc_to_nnrc_base e)
      = nnrc_core_eval brand_relation_brands cenv σo (nnrc_to_nnrc_base e).
    Proof.
      intros ind ag.
      apply nnrc_core_eval_lookup_equiv_on.
      eapply pretest_indep_agree; eauto.
    Qed.

    Lemma pretest_eval_typed cenv (Γ:tbindings) σ e τ :
      bindings_type cenv τc ->
      bindings_type σ Γ ->
      nnrc_core_type τc Γ e τ ->
      exists d, nnrc_core_eval brand_relation_brands cenv σ e = Some d /\ data_type d τ.
    Proof.
      intros.
      eapply typed_nnrc_core_yields_typed_data; eauto.
    Qed.

    Lemma pretest_eval_bool cenv (Γ:tbindings) σ e :
      bindings_type cenv τc ->
      bindings_type σ Γ ->
      nnrc_core_type τc Γ e Bool ->
      exists b, nnrc_core_eval brand_relation_brands cenv σ e = Some (dbool b).
    Proof.
      intros tcenv benv ty.
      destruct (pretest_eval_typed _ _ _ _ _ tcenv benv ty) as [d [eqq dt]].
      apply data_type_Bool_inv in dt.
      destruct dt as [b ?]; subst; eauto.
    Qed.

    Lemma pretest_bindings_cons σ Γ x d τ :
      bindings_type σ Γ ->
      data_type d τ ->
      bindings_type ((x,d)::σ) ((x,τ)::Γ).
    Proof.
      intros; constructor; simpl; auto.
    Qed.

    (** A weakened condition holds whenever the condition does. *)
    Lemma pretest_weaken_correct dep c : forall w (τi τo:tbindings),
      pretest_weaken dep c = Some w ->
      pretest_agree dep τi τo ->
      nnrc_core_type τc τi (nnrc_to_nnrc_base c) Bool ->
      nnrc_core_type τc τo (nnrc_to_nnrc_base w) Bool
      /\ (forall cenv σi σo,
             bindings_type cenv τc ->
             bindings_type σi τi ->
             bindings_type σo τo ->
             pretest_agree dep σi σo ->
             nnrc_core_eval brand_relation_brands cenv σi (nnrc_to_nnrc_base c) = Some (dbool true) ->
             nnrc_core_eval brand_relation_brands cenv σo (nnrc_to_nnrc_base w) = Some (dbool true)).
    Proof.
      induction c; intros w τi τo wk agt ty; cbn [pretest_weaken] in wk;
        match type of wk with
        | (if pretest_indep ?d ?x then _ else _) = _ =>
          case_eq (pretest_indep d x); intros ind; rewrite ind in wk
        end;
        try discriminate;
        try (invcs wk; split;
             [eapply pretest_indep_type; eauto
             | intros cenv σi σo ? ? ? ag ev;
               rewrite <- (pretest_indep_eval _ _ _ _ _ ind ag); trivial]).
      destruct b; try discriminate.
      - (* and *)
        simpl in ty; invcs ty.
        match goal with [H:binary_op_type _ _ _ _ |- _] => invcs H end.
        case_eq (pretest_weaken dep c1); [intros w1 eq1 | intros eq1];
          (case_eq (pretest_weaken dep c2); [intros w2 eq2 | intros eq2]);
          rewrite ?eq1, ?eq2 in wk; try discriminate; invcs wk.
        + destruct (IHc1 _ _ _ eq1 agt) as [t1 e1]; trivial.
          destruct (IHc2 _ _ _ eq2 agt) as [t2 e2]; trivial.
          split.
          * simpl; econstructor; eauto; constructor.
          * intros cenv σi σo bc bi bo ag ev; simpl in ev.
            destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c1)) as [b1 ev1]; trivial.
            destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c2)) as [b2 ev2]; trivial.
            rewrite ev1, ev2 in ev; simpl in ev.
            unfold unbdata in ev.
            destruct b1; destruct b2; try discriminate.
            simpl. rewrite (e1 cenv σi σo), (e2 cenv σi σo); trivial.
        + destruct (IHc1 _ _ _ eq1 agt) as [t1 e1]; trivial.
          split; trivial.
          intros cenv σi σo bc bi bo ag ev; simpl in ev.
          destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c1)) as [b1 ev1]; trivial.
          destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c2)) as [b2 ev2]; trivial.
          rewrite ev1, ev2 in ev; simpl in ev.
          unfold unbdata in ev.
          destruct b1; destruct b2; try discriminate.
          apply (e1 cenv σi σo); trivial.
        + destruct (IHc2 _ _ _ eq2 agt) as [t2 e2]; trivial.
          split; trivial.
          intros cenv σi σo bc bi bo ag ev; simpl in ev.
          destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c1)) as [b1 ev1]; trivial.
          destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c2)) as [b2 ev2]; trivial.
          rewrite ev1, ev2 in ev; simpl in ev.
          unfold unbdata in ev.
          destruct b1; destruct b2; try discriminate.
          apply (e2 cenv σi σo); trivial.
      - (* or *)
        simpl in ty; invcs ty.
        match goal with [H:binary_op_type _ _ _ _ |- _] => invcs H end.
        case_eq (pretest_weaken dep c1); [intros w1 eq1 | intros eq1];
          (case_eq (pretest_weaken dep c2); [intros w2 eq2 | intros eq2]);
          rewrite ?eq1, ?eq2 in wk; try discriminate; invcs wk.
        destruct (IHc1 _ _ _ eq1 agt) as [t1 e1]; trivial.
        destruct (IHc2 _ _ _ eq2 agt) as [t2 e2]; trivial.
        split.
        + simpl; econstructor; eauto; constructor.
        + intros cenv σi σo bc bi bo ag ev; simpl in ev.
          destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c1)) as [b1 ev1]; trivial.
          destruct (pretest_eval_bool cenv τi σi (nnrc_to_nnrc_base c2)) as [b2 ev2]; trivial.
          destruct (pretest_eval_bool cenv τo σo (nnrc_to_nnrc_base w1)) as [b3 ev3]; trivial.
          destruct (pretest_eval_bool cenv τo σo (nnrc_to_nnrc_base w2)) as [b4 ev4]; trivial.
          rewrite ev1, ev2 in ev; simpl in ev.
          unfold unbdata in ev.
          simpl; rewrite ev3, ev4; simpl; unfold unbdata.
          destruct b1.
          * rewrite (e1 cenv σi σo) in ev3; trivial. invcs ev3. reflexivity.
          * destruct b2; try discriminate.
            rewrite (e2 cenv σi σo) in ev4; trivial. invcs ev4.
            rewrite Bool.orb_true_r; reflexivity.
    Qed.

    (** A loop whose iterations all give the empty bag is empty. *)
    Lemma pretest_flatten_nil {A} (f:A -> option data) l :
      (forall x, In x l -> f x = Some (dcoll nil)) ->
      exists l', lift_map f l = Some l' /\ oflatten l' = Some nil.
    Proof.
      induction l as [|a l IHl]; simpl; intros H.
      - exists nil; split; reflexivity.
      - destruct IHl as [l' [eq1 eq2]]; [auto| ].
        rewrite (H a), eq1 by auto; simpl.
        exists (dcoll nil :: l'); split; trivial.
        rewrite (oflatten_cons nil l' nil); trivial.
    Qed.

    Lemma pretest_flatten_nil_inv l d :
      oflatten l = Some nil -> In d l -> d = dcoll nil.
    Proof.
      revert d.
      induction l as [|a l IHl]; intros d fl inn; simpl in *; [tauto| ].
      unfold oflatten in fl; simpl in fl.
      destruct a; try discriminate.
      fold (oflatten l) in fl.
      case_eq (oflatten l); [intros l' eqq | intros eqq]; rewrite eqq in fl;
        simpl in fl; try discriminate.
      inversion fl as [app]; clear fl.
      apply List.app_eq_nil in app; destruct app; subst.
      destruct inn; subst; auto.
    Qed.

    Lemma pretest_lift_map_In {A B} (f:A -> option B) l l' x :
      lift_map f l = Some l' ->
      In x l ->
      exists y, f x = Some y /\ In y l'.
    Proof.
      revert l'.
      induction l as [|a l IHl]; simpl; intros l' eqq inn; [tauto| ].
      case_eq (f a); [intros b eqa | intros eqa]; rewrite eqa in eqq; try discriminate.
      apply some_lift in eqq.
      destruct eqq as [r eqr ?]; subst l'.
      destruct inn as [ax|inn].
      - subst a; exists b; simpl; auto.
      - destruct (IHl _ eqr inn) as [y [eqy iny]].
        exists y; simpl; auto.
    Qed.

    Definition pretest_walk_spec (b:nnrc) : Prop :=
      forall dep p (τi τo:tbindings) τ,
        pretest_walk dep b = Some p ->
        pretest_agree dep τi τo ->
        nnrc_core_type τc τi (nnrc_to_nnrc_base b) (Coll τ) ->
        nnrc_core_type τc τo (nnrc_to_nnrc_base p) Bool
        /\ (forall cenv σi σo,
               bindings_type cenv τc ->
               bindings_type σi τi ->
               bindings_type σo τo ->
               pretest_agree dep σi σo ->
               nnrc_core_eval brand_relation_brands cenv σo (nnrc_to_nnrc_base p) = Some (dbool false) ->
               nnrc_core_eval brand_relation_brands cenv σi (nnrc_to_nnrc_base b) = Some (dcoll nil)).

    Lemma pretest_empty_eq e : pretest_empty e = true -> e = NNRCConst (dcoll nil).
    Proof.
      destruct e; try discriminate.
      destruct d; try discriminate.
      destruct l; try discriminate.
      reflexivity.
    Qed.

    (* the second part is for the body of a flattened loop, which the walk reaches
       two constructors down *)
    Lemma pretest_walk_correct_aux b :
      pretest_walk_spec b
      /\ match b with
         | NNRCFor _ _ b1 => pretest_walk_spec b1
         | _ => True
         end.
    Proof.
      induction b;
        try (split; [intros ? ? ? ? ? wk; discriminate wk | exact I]).
      - (* unop *)
        split; [|exact I].
        intros dep p τi τo τ wk agt ty.
        destruct u; try discriminate wk.
        destruct b; try discriminate wk.
        destruct IHb as [_ IHb]; simpl in IHb.
        rename v into x, b1 into s, b2 into b.
        simpl in ty; invcs ty.
        match goal with [H:unary_op_type _ _ _ |- _] => invcs H end.
        match goal with [H:nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _] => invcs H end.
        pretest_coll.
        match goal with
        | [Hs:nnrc_core_type _ _ (nnrc_to_nnrc_base s) (Coll ?t),
           Hb:nnrc_core_type _ _ (nnrc_to_nnrc_base b) _ |- _] =>
          rename Hs into tys, Hb into tyb, t into τx
        end.
        simpl in wk.
        case_eq (pretest_indep dep s); intros ind; rewrite ind in wk.
        + pose proof (pretest_indep_type _ _ _ _ _ ind agt tys) as tyso.
          case_eq (pretest_walk (remove string_dec x dep) b);
            [intros q eqq | intros eqq]; rewrite eqq in wk.
          2: {
            (* the test that the collection is not empty *)
            destruct (pretest_selective s); try discriminate wk.
            invcs wk.
            split.
            - simpl. eapply type_cNNRCBinop.
              + apply type_OpLt.
              + apply type_cNNRCConst; simpl; repeat constructor.
              + eapply type_cNNRCUnop; [apply type_OpCount|eauto].
            - intros cenv σi σo bc bi bo ag ev.
              destruct (pretest_eval_typed _ _ _ _ _ bc bi tys) as [d [evs dt]].
              invcs dt; pretest_coll.
              rename dl into l.
              assert (evso:=evs).
              rewrite (pretest_indep_eval _ _ _ _ _ ind ag) in evso.
              simpl in ev |- *.
              rewrite evso in ev. rewrite evs.
              destruct l; [reflexivity|discriminate ev].
          }
          invcs wk.
          destruct (IHb _ _ _ ((x,τx)::τo) _ eqq (pretest_agree_remove _ _ _ _ _ agt) tyb)
            as [tyq evq].
          split.
          * simpl. eapply type_cNNRCBinop.
            -- apply type_OpLt.
            -- apply type_cNNRCConst; simpl; repeat constructor.
            -- eapply type_cNNRCUnop; [apply type_OpCount| ].
               eapply type_cNNRCUnop; [apply type_OpFlatten| ].
               eapply type_cNNRCFor; [eauto| ].
               eapply type_cNNRCIf; [eauto| | ].
               ++ eapply type_cNNRCUnop; [apply type_OpBag| ].
                  apply (@type_cNNRCConst _ _ Unit); simpl; repeat constructor.
               ++ apply type_cNNRCConst; simpl; repeat constructor.
          * intros cenv σi σo bc bi bo ag ev.
            destruct (pretest_eval_typed _ _ _ _ _ bc bi tys) as [d [evs dt]].
            invcs dt; pretest_coll.
            rename dl into l.
            assert (evso:=evs).
            rewrite (pretest_indep_eval _ _ _ _ _ ind ag) in evso.
            simpl in ev |- *.
            rewrite evso in ev. rewrite evs.
            match type of ev with
            | context [lift_map ?f l] => case_eq (lift_map f l)
            end; [intros lq eqlq | intros eqlq]; rewrite eqlq in ev; simpl in ev; try discriminate.
            case_eq (oflatten lq); [intros lf eqlf | intros eqlf]; rewrite eqlf in ev;
              simpl in ev; try discriminate.
            assert (lf = nil).
            { destruct lf; trivial. discriminate ev. }
            subst lf.
            destruct (pretest_flatten_nil
                        (fun d1 => nnrc_core_eval brand_relation_brands cenv ((x,d1)::σi) (nnrc_to_nnrc_base b)) l)
              as [l' [eql eqf]].
            -- intros d inn.
               assert (dtd:data_type d τx)
                 by (match goal with [H:Forall _ l |- _] => rewrite Forall_forall in H; auto end).
               apply (evq cenv ((x,d)::σi) ((x,d)::σo)); trivial.
               ++ apply pretest_bindings_cons; trivial.
               ++ apply pretest_bindings_cons; trivial.
               ++ apply pretest_agree_remove; trivial.
               ++ destruct (pretest_lift_map_In _ _ _ _ eqlq inn) as [dq [evd inq]].
                  destruct (pretest_eval_bool cenv ((x,τx)::τo) ((x,d)::σo) (nnrc_to_nnrc_base q))
                    as [bq evb]; trivial.
                  { apply pretest_bindings_cons; trivial. }
                  rewrite evb in evd |- *.
                  destruct bq; trivial.
                  invcs evd.
                  pose proof (pretest_flatten_nil_inv _ _ eqlf inq) as bad.
                  discriminate bad.
            -- rewrite eql; simpl. rewrite eqf; reflexivity.
        + destruct (IHb _ _ _ τo _ wk (pretest_agree_add _ _ _ _ _ agt) tyb) as [tyq evq].
          split; trivial.
          intros cenv σi σo bc bi bo ag ev.
          destruct (pretest_eval_typed _ _ _ _ _ bc bi tys) as [d [evs dt]].
          invcs dt; pretest_coll.
          rename dl into l.
          simpl; rewrite evs.
          destruct (pretest_flatten_nil
                      (fun d1 => nnrc_core_eval brand_relation_brands cenv ((x,d1)::σi) (nnrc_to_nnrc_base b)) l)
            as [l' [eql eqf]].
          * intros d inn.
            assert (dtd:data_type d τx)
              by (match goal with [H:Forall _ l |- _] => rewrite Forall_forall in H; auto end).
            apply (evq cenv ((x,d)::σi) σo); trivial.
            -- apply pretest_bindings_cons; trivial.
            -- apply pretest_agree_add; trivial.
          * rewrite eql; simpl. rewrite eqf; reflexivity.
      - (* let *)
        split; [|exact I].
        destruct IHb2 as [IHb _].
        intros dep p τi τo τ wk agt ty.
        rename v into x, b1 into e, b2 into b.
        simpl in ty; invcs ty.
        match goal with
        | [He:nnrc_core_type _ _ (nnrc_to_nnrc_base e) ?t,
           Hb:nnrc_core_type _ _ (nnrc_to_nnrc_base b) _ |- _] =>
          rename He into tye, Hb into tyb, t into τx
        end.
        simpl in wk.
        case_eq (pretest_indep dep e); intros ind; rewrite ind in wk.
        + apply some_lift in wk.
          destruct wk as [q wk ?]; subst p.
          destruct (IHb _ _ _ ((x,τx)::τo) _ wk (pretest_agree_remove _ _ _ _ _ agt) tyb)
            as [tyq evq].
          pose proof (pretest_indep_type _ _ _ _ _ ind agt tye) as tyeo.
          split.
          * simpl; econstructor; eauto.
          * intros cenv σi σo bc bi bo ag ev.
            destruct (pretest_eval_typed _ _ _ _ _ bc bi tye) as [d [eve dt]].
            assert (eveo:=eve).
            rewrite (pretest_indep_eval _ _ _ _ _ ind ag) in eveo.
            simpl in ev |- *.
            rewrite eveo in ev. rewrite eve.
            apply (evq cenv ((x,d)::σi) ((x,d)::σo)); trivial.
            -- apply pretest_bindings_cons; trivial.
            -- apply pretest_bindings_cons; trivial.
            -- apply pretest_agree_remove; trivial.
        + destruct (IHb _ _ _ τo _ wk (pretest_agree_add _ _ _ _ _ agt) tyb) as [tyq evq].
          split; trivial.
          intros cenv σi σo bc bi bo ag ev.
          destruct (pretest_eval_typed _ _ _ _ _ bc bi tye) as [d [eve dt]].
          simpl; rewrite eve.
          apply (evq cenv ((x,d)::σi) σo); trivial.
          * apply pretest_bindings_cons; trivial.
          * apply pretest_agree_add; trivial.
      - (* for *)
        split; [intros ? ? ? ? ? wk; discriminate wk | ].
        apply IHb2.
      - (* if *)
        split; [|exact I].
        destruct IHb2 as [IHb _].
        destruct IHb3 as [IHb' _].
        intros dep p τi τo τ wk agt ty.
        rename b1 into c, b2 into b, b3 into b'.
        simpl in ty; invcs ty.
        match goal with
        | [Hc:nnrc_core_type _ _ (nnrc_to_nnrc_base c) _,
           Hb:nnrc_core_type _ _ (nnrc_to_nnrc_base b) _ |- _] =>
          rename Hc into tyc, Hb into tyb
        end.
        simpl in wk.
        case_eq (pretest_empty b'); intros emp; rewrite emp in wk.
        2: {
          (* the first branch is the empty one *)
          case_eq (pretest_empty b); intros emp1; rewrite emp1 in wk;
            try discriminate wk.
          apply pretest_empty_eq in emp1; subst b.
          match goal with
          | [Hb':nnrc_core_type _ _ (nnrc_to_nnrc_base b') _ |- _] =>
            destruct (IHb' _ _ _ _ _ wk agt Hb') as [tyq evq]
          end.
          split; trivial.
          intros cenv σi σo bc bi bo ag ev.
          destruct (pretest_eval_bool _ _ _ _ bc bi tyc) as [bb evc].
          simpl; rewrite evc.
          destruct bb; trivial.
          apply (evq cenv σi σo); trivial.
        }
        apply pretest_empty_eq in emp; subst b'.
        (* the body is empty if it is when the condition holds *)
        assert (branch:forall cenv σi,
                   bindings_type cenv τc ->
                   bindings_type σi τi ->
                   (nnrc_core_eval brand_relation_brands cenv σi (nnrc_to_nnrc_base c) = Some (dbool true) ->
                    nnrc_core_eval brand_relation_brands cenv σi (nnrc_to_nnrc_base b) = Some (dcoll nil)) ->
                   nnrc_core_eval brand_relation_brands cenv σi
                                  (nnrc_to_nnrc_base (NNRCIf c b (NNRCConst (dcoll nil))))
                   = Some (dcoll nil)).
        { intros cenv σi bc bi H.
          destruct (pretest_eval_bool _ _ _ _ bc bi tyc) as [bb evc].
          simpl; rewrite evc.
          destruct bb; auto. }
        case_eq (pretest_weaken dep c); [intros w eqw | intros eqw]; rewrite eqw in wk;
          (case_eq (pretest_walk dep b); [intros q eqq | intros eqq]); rewrite eqq in wk;
            try discriminate; invcs wk.
        + destruct (pretest_weaken_correct _ _ _ _ _ eqw agt tyc) as [tyw evw].
          destruct (IHb _ _ _ _ _ eqq agt tyb) as [tyq evq].
          split.
          * simpl; econstructor; eauto.
            apply type_cNNRCConst; simpl; repeat constructor.
          * intros cenv σi σo bc bi bo ag ev.
            apply branch; trivial; intros evc.
            apply (evq cenv σi σo); trivial.
            simpl in ev.
            rewrite (evw cenv σi σo bc bi bo ag evc) in ev; trivial.
        + destruct (pretest_weaken_correct _ _ _ _ _ eqw agt tyc) as [tyw evw].
          split; trivial.
          intros cenv σi σo bc bi bo ag ev.
          apply branch; trivial; intros evc.
          rewrite (evw cenv σi σo bc bi bo ag evc) in ev; discriminate.
        + destruct (IHb _ _ _ _ _ eqq agt tyb) as [tyq evq].
          split; trivial.
          intros cenv σi σo bc bi bo ag ev.
          apply branch; trivial; intros _.
          apply (evq cenv σi σo); trivial.
      - (* either *)
        split; [|exact I].
        destruct IHb2 as [IHb _].
        destruct IHb3 as [IHb' _].
        intros dep p τi τo τ wk agt ty.
        rename b1 into e, b2 into b, b3 into b', v into xl, v0 into xr.
        simpl in ty; invcs ty.
        match goal with
        | [He:nnrc_core_type _ _ (nnrc_to_nnrc_base e) (Either ?l ?r),
           Hb:nnrc_core_type _ _ (nnrc_to_nnrc_base b) _ |- _] =>
          rename He into tye, Hb into tyb, l into τl, r into τr
        end.
        simpl in wk.
        case_eq (pretest_empty b'); intros emp; rewrite emp in wk.
        2: {
          (* the first branch is the empty one *)
          case_eq (pretest_empty b); intros emp1; rewrite emp1 in wk;
            try discriminate wk.
          apply pretest_empty_eq in emp1; subst b.
          match goal with
          | [Hb':nnrc_core_type _ _ (nnrc_to_nnrc_base b') _ |- _] =>
            rename Hb' into tyb'
          end.
          case_eq (pretest_indep dep e); intros ind; rewrite ind in wk.
          + apply some_lift in wk.
            destruct wk as [q wk ?]; subst p.
            destruct (IHb' _ _ _ ((xr,τr)::τo) _ wk (pretest_agree_remove _ _ _ _ _ agt) tyb')
              as [tyq evq].
            pose proof (pretest_indep_type _ _ _ _ _ ind agt tye) as tyeo.
            split.
            * simpl; econstructor; eauto.
              apply type_cNNRCConst; simpl; repeat constructor.
            * intros cenv σi σo bc bi bo ag ev.
              destruct (pretest_eval_typed _ _ _ _ _ bc bi tye) as [d [eve dt]].
              assert (eveo:=eve).
              rewrite (pretest_indep_eval _ _ _ _ _ ind ag) in eveo.
              simpl in ev |- *.
              rewrite eveo in ev. rewrite eve.
              apply data_type_Either_inv in dt.
              destruct dt as [[dl [? dtl]]|[dr [? dtr]]]; subst; trivial.
              apply (evq cenv ((xr,dr)::σi) ((xr,dr)::σo)); trivial.
              -- apply pretest_bindings_cons; trivial.
              -- apply pretest_bindings_cons; trivial.
              -- apply pretest_agree_remove; trivial.
          + destruct (IHb' _ _ _ τo _ wk (pretest_agree_add _ _ _ _ _ agt) tyb') as [tyq evq].
            split; trivial.
            intros cenv σi σo bc bi bo ag ev.
            destruct (pretest_eval_typed _ _ _ _ _ bc bi tye) as [d [eve dt]].
            simpl; rewrite eve.
            apply data_type_Either_inv in dt.
            destruct dt as [[dl [? dtl]]|[dr [? dtr]]]; subst; trivial.
            apply (evq cenv ((xr,dr)::σi) σo); trivial.
            * apply pretest_bindings_cons; trivial.
            * apply pretest_agree_add; trivial.
        }
        apply pretest_empty_eq in emp; subst b'.
        case_eq (pretest_indep dep e); intros ind; rewrite ind in wk.
        + apply some_lift in wk.
          destruct wk as [q wk ?]; subst p.
          destruct (IHb _ _ _ ((xl,τl)::τo) _ wk (pretest_agree_remove _ _ _ _ _ agt) tyb)
            as [tyq evq].
          pose proof (pretest_indep_type _ _ _ _ _ ind agt tye) as tyeo.
          split.
          * simpl; econstructor; eauto.
            apply type_cNNRCConst; simpl; repeat constructor.
          * intros cenv σi σo bc bi bo ag ev.
            destruct (pretest_eval_typed _ _ _ _ _ bc bi tye) as [d [eve dt]].
            assert (eveo:=eve).
            rewrite (pretest_indep_eval _ _ _ _ _ ind ag) in eveo.
            simpl in ev |- *.
            rewrite eveo in ev. rewrite eve.
            apply data_type_Either_inv in dt.
            destruct dt as [[dl [? dtl]]|[dr [? dtr]]]; subst; trivial.
            apply (evq cenv ((xl,dl)::σi) ((xl,dl)::σo)); trivial.
            -- apply pretest_bindings_cons; trivial.
            -- apply pretest_bindings_cons; trivial.
            -- apply pretest_agree_remove; trivial.
        + destruct (IHb _ _ _ τo _ wk (pretest_agree_add _ _ _ _ _ agt) tyb) as [tyq evq].
          split; trivial.
          intros cenv σi σo bc bi bo ag ev.
          destruct (pretest_eval_typed _ _ _ _ _ bc bi tye) as [d [eve dt]].
          simpl; rewrite eve.
          apply data_type_Either_inv in dt.
          destruct dt as [[dl [? dtl]]|[dr [? dtr]]]; subst; trivial.
          apply (evq cenv ((xl,dl)::σi) σo); trivial.
          * apply pretest_bindings_cons; trivial.
          * apply pretest_agree_add; trivial.
    Qed.

    Lemma pretest_walk_correct b : pretest_walk_spec b.
    Proof.
      apply pretest_walk_correct_aux.
    Qed.

  End typed_walk.

  Section correctness.
    Context {m:basic_model}.

    Lemma tfor_pretest_arrow (y:var) (u b p:nnrc) :
      pretest_walk (y::nil) b = Some p ->
      tnnrc_rewrites_to (NNRCUnop OpFlatten (NNRCFor y u b))
                        (NNRCIf p (NNRCUnop OpFlatten (NNRCFor y u b)) (NNRCConst (dcoll nil))).
    Proof.
      intros wk τcenv τenv τout ty.
      assert (ty' := ty).
      unfold nnrc_type in ty'; simpl in ty'; invcs ty'.
      match goal with [H:unary_op_type _ _ _ |- _] => invcs H end.
      match goal with [H:nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _] => invcs H end.
      pretest_coll.
      match goal with
      | [Hs:nnrc_core_type _ _ (nnrc_to_nnrc_base u) (Coll ?t),
         Hb:nnrc_core_type _ _ (nnrc_to_nnrc_base b) _ |- _] =>
        rename Hs into tyu, Hb into tyb, t into τy
      end.
      destruct (pretest_walk_correct τcenv _ _ _ _ _ _ wk (pretest_agree_outer y τy τenv) tyb)
        as [typ evp].
      split.
      - unfold nnrc_type in *; simpl.
        econstructor; eauto.
        apply type_cNNRCConst; simpl; repeat constructor.
      - intros cenv env bc be.
        unfold nnrc_eval.
        destruct (pretest_eval_bool _ _ _ _ _ bc be typ) as [bp evb].
        destruct bp.
        + simpl; simpl in evb; rewrite evb; reflexivity.
        + destruct (pretest_eval_typed _ _ _ _ _ _ bc be tyu) as [d [evu dt]].
          invcs dt; pretest_coll.
          rename dl into l.
          destruct (pretest_flatten_nil
                      (fun d1 => nnrc_core_eval brand_relation_brands cenv ((y,d1)::env) (nnrc_to_nnrc_base b)) l)
            as [l' [eql eqf]].
          * intros d inn.
            assert (dtd:data_type d τy)
              by (match goal with [H:Forall _ l |- _] => rewrite Forall_forall in H; auto end).
            apply (evp cenv ((y,d)::env) env); trivial.
            -- apply pretest_bindings_cons; trivial.
            -- apply pretest_agree_outer.
          * simpl. rewrite evb, evu, eql; simpl. rewrite eqf; reflexivity.
    Qed.

    Lemma pretest_guard_correctness (c:nnrc) :
      tnnrc_rewrites_to c (pretest_guard c).
    Proof.
      destruct c; try reflexivity.
      destruct u; try reflexivity.
      destruct c; try reflexivity.
      simpl.
      case_eq (pretest_walk (v :: nil) c2); [intros p wk | intros wk].
      - apply tfor_pretest_arrow; trivial.
      - reflexivity.
    Qed.

    Lemma pretest_place_correctness scope known b :
      tnnrc_rewrites_to b (pretest_place scope known b).
    Proof.
      revert scope known.
      induction b; intros scope known; try reflexivity.
      - destruct u; try reflexivity.
        destruct b; try reflexivity.
        simpl.
        case_eq (pretest_walk (v :: nil) b2); [intros p wk | intros wk].
        + destruct (pretest_indep scope p
                    || existsb (fun c => if nnrc_eqdec p c then true else false) known)%bool.
          * reflexivity.
          * apply tfor_pretest_arrow; trivial.
        + reflexivity.
      - simpl.
        apply tproper_NNRCLet; [reflexivity|reflexivity|apply IHb2].
      - simpl.
        destruct (pretest_empty b3).
        + apply tproper_NNRCIf; [reflexivity|apply IHb2|reflexivity].
        + destruct (pretest_empty b2); [|reflexivity].
          apply tproper_NNRCIf; [reflexivity|reflexivity|apply IHb3].
      - simpl.
        destruct (pretest_empty b3).
        + apply tproper_NNRCEither;
            [reflexivity|reflexivity|apply IHb2|reflexivity|reflexivity].
        + destruct (pretest_empty b2); [|reflexivity].
          apply tproper_NNRCEither;
            [reflexivity|reflexivity|reflexivity|reflexivity|apply IHb3].
    Qed.

    Lemma tfor_pretest_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tfor_pretest_fun e).
    Proof.
      destruct e; try reflexivity.
      destruct u; try reflexivity.
      destruct e; try reflexivity.
      simpl.
      apply tproper_NNRCUnop; [reflexivity| ].
      apply tproper_NNRCFor; [reflexivity|reflexivity| ].
      apply pretest_place_correctness.
    Qed.

  End correctness.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Local Notation V x := (NNRCVar x).
    Local Notation C x := (NNRCGetConstant x).
    Local Notation dot a e := (NNRCUnop (OpDot a) e).
    Local Notation empty := (NNRCConst (dcoll nil)).
    Local Notation bag e := (NNRCUnop OpBag e).
    Local Notation flatten_for x s b := (NNRCUnop OpFlatten (NNRCFor x s b)).
    Local Notation field_is a x s :=
      (NNRCBinop OpEqual (dot a (V x)) (NNRCConst (dstring s))).
    Local Notation name_is x s := (field_is "name" x s).
    Local Notation exists_in m s p :=
      (NNRCBinop OpLt (NNRCConst (dnat 0%Z))
                 (NNRCUnop OpCount
                           (flatten_for m s
                              (NNRCIf p (bag (NNRCConst dunit)) empty)))).

    (** *** The condition of a loop *)

    (* a test on the loop variable only *)
    Example pretest_loop_variable :
      let e := flatten_for "x" (C "T")
                 (NNRCIf (name_is "x" "A") (bag (V "x")) empty) in
      pretest_guard e = e.
    Proof. reflexivity. Qed.

    (* an independent test below a dependent let and a dependent null test *)
    Example pretest_below_let_and_either :
      let e := flatten_for "x" (C "T")
                 (NNRCLet "y" (dot "a" (V "x"))
                    (NNRCEither (dot "b" (V "y"))
                                "z" (NNRCIf (V "k") (bag (V "z")) empty)
                                "w" empty)) in
      pretest_guard e = NNRCIf (V "k") e empty.
    Proof. reflexivity. Qed.

    (* [x] is rebound by an independent let: its inner occurrences do not
       depend on the loop *)
    Example pretest_rebound_by_let :
      let e := flatten_for "x" (C "T")
                 (NNRCLet "x" (C "c") (NNRCIf (V "x") (bag (V "x")) empty)) in
      pretest_guard e = NNRCIf (NNRCLet "x" (C "c") (V "x")) e empty.
    Proof. reflexivity. Qed.

    (* the independent name [v] is rebound by a dependent loop: its inner
       occurrences depend on the loop *)
    Example pretest_rebound_by_loop :
      let e := flatten_for "x" (C "T")
                 (flatten_for "v" (dot "l" (V "x"))
                    (NNRCIf (dot "a" (V "v")) (bag (V "v")) empty)) in
      pretest_guard e = e.
    Proof. reflexivity. Qed.

    (* the else branch is not the empty bag *)
    Example pretest_else_not_empty :
      let e := flatten_for "x" (C "T")
                 (NNRCIf (V "k") (bag (V "x")) (bag (V "x"))) in
      pretest_guard e = e.
    Proof. reflexivity. Qed.

    (* the empty bag in the first branch of a test: its condition is not
       tested, the test below it is *)
    Example pretest_below_if_empty_first :
      let e := flatten_for "x" (C "T")
                 (NNRCIf (V "x") empty
                         (NNRCIf (V "k") (bag (V "x")) empty)) in
      pretest_guard e = NNRCIf (V "k") e empty.
    Proof. reflexivity. Qed.

    (* the empty bag in the left branch of a dependent null test *)
    Example pretest_below_either_empty_first :
      let e := flatten_for "x" (C "T")
                 (NNRCEither (dot "a" (V "x"))
                             "w" empty
                             "z" (NNRCIf (V "k") (bag (V "z")) empty)) in
      pretest_guard e = NNRCIf (V "k") e empty.
    Proof. reflexivity. Qed.

    (* the same for an independent null test, which is kept in the condition *)
    Example pretest_independent_either_empty_first :
      let e := flatten_for "x" (C "T")
                 (NNRCEither (C "o")
                             "w" empty
                             "z" (NNRCIf (V "z") (bag (V "x")) empty)) in
      pretest_guard e
      = NNRCIf (NNRCEither (C "o")
                           "w" (NNRCConst (dbool false))
                           "z" (V "z"))
               e empty.
    Proof. reflexivity. Qed.

    (* the negation of an independent condition is not tested *)
    Example pretest_if_empty_first_no_test :
      let e := flatten_for "x" (C "T")
                 (NNRCIf (V "k") empty (bag (V "x"))) in
      pretest_guard e = e.
    Proof. reflexivity. Qed.

    (** *** The step *)

    (* TPC-H q07 in small: the nations [n] depend on [k], the [m] on [y] *)
    Definition pretest_ex_q07_loop : nnrc :=
      flatten_for "y" (dot "ys" (V "x"))
        (flatten_for "n" (dot "ns" (V "k"))
           (flatten_for "m" (dot "ms" (V "y"))
              (NNRCIf (NNRCBinop OpOr
                         (NNRCBinop OpAnd (name_is "n" "A") (name_is "m" "B"))
                         (NNRCBinop OpAnd (name_is "n" "B") (name_is "m" "A")))
                      (bag (V "y")) empty))).

    Definition pretest_ex_q07 : nnrc :=
      flatten_for "x" (C "T")
        (NNRCEither (dot "k" (V "x")) "k" pretest_ex_q07_loop "w" empty).

    Definition pretest_ex_q07_test : nnrc :=
      exists_in "n" (dot "ns" (V "k"))
                (NNRCBinop OpOr (name_is "n" "A") (name_is "n" "B")).

    (* the loop on [y] is guarded, inside the left branch *)
    Example pretest_q07 :
      tfor_pretest_fun pretest_ex_q07
      = flatten_for "x" (C "T")
          (NNRCEither (dot "k" (V "x"))
                      "k" (NNRCIf pretest_ex_q07_test pretest_ex_q07_loop empty)
                      "w" empty).
    Proof. reflexivity. Qed.

    Example pretest_q07_twice :
      tfor_pretest_fun (tfor_pretest_fun pretest_ex_q07)
      = tfor_pretest_fun pretest_ex_q07.
    Proof. reflexivity. Qed.

    (* the same below the other branch of the null test *)
    Example pretest_q07_empty_first :
      let e l := flatten_for "x" (C "T")
                   (NNRCEither (dot "k" (V "x")) "w" empty "k" l) in
      tfor_pretest_fun (e pretest_ex_q07_loop)
      = e (NNRCIf pretest_ex_q07_test pretest_ex_q07_loop empty)
      /\ tfor_pretest_fun (tfor_pretest_fun (e pretest_ex_q07_loop))
         = tfor_pretest_fun (e pretest_ex_q07_loop).
    Proof. split; reflexivity. Qed.

    (* the existence test is itself a loop, which the step leaves alone *)
    Example pretest_q07_test_stable :
      nnrc_pretest_cost pretest_ex_q07_test = 0.
    Proof. reflexivity. Qed.

    (* the condition does not depend on the scope of the outer loop: it is not
       placed inside of it *)
    Example pretest_not_in_scope :
      let e := flatten_for "x" (C "T")
                 (flatten_for "y" (dot "ys" (V "x"))
                    (flatten_for "n" (C "N")
                       (NNRCIf (name_is "n" "A") (bag (V "y")) empty))) in
      tfor_pretest_fun e = e.
    Proof. reflexivity. Qed.

    (* TPC-H q03 in small: the test on the customer [c] sits below the test on
       the order [o] *)
    Definition pretest_ex_q03_loop : nnrc :=
      flatten_for "o" (dot "os" (V "c"))
        (NNRCIf (NNRCBinop OpLt (dot "date" (V "o")) (C "d"))
                (NNRCIf (field_is "segment" "c" "B") (bag (V "o")) empty)
                empty).

    Example pretest_q03 :
      tfor_pretest_fun (flatten_for "c" (C "C") pretest_ex_q03_loop)
      = flatten_for "c" (C "C")
          (NNRCIf (field_is "segment" "c" "B") pretest_ex_q03_loop empty).
    Proof. reflexivity. Qed.

    Example pretest_q03_cost :
      nnrc_pretest_cost (flatten_for "c" (C "C") pretest_ex_q03_loop) = 1
      /\ nnrc_pretest_cost
           (tfor_pretest_fun (flatten_for "c" (C "C") pretest_ex_q03_loop)) = 0.
    Proof. split; reflexivity. Qed.

    (* a condition tested on the way is not tested again *)
    Example pretest_known :
      let e := flatten_for "c" (C "C")
                 (NNRCIf (field_is "segment" "c" "B")
                         (NNRCLet "a" (C "d") pretest_ex_q03_loop) empty) in
      tfor_pretest_fun e = e.
    Proof. reflexivity. Qed.

    (** *** Loops over a selection *)

    Local Notation lookup a s v := (NNRCBinop (OpBagLookup a) s v).
    Local Notation left_ e := (NNRCUnop OpLeft e).
    Local Notation asia := (left_ (NNRCConst (dstring "ASIA"))).
    Local Notation not_empty s :=
      (NNRCBinop OpLt (NNRCConst (dnat 0%Z)) (NNRCUnop OpCount s)).

    (* TPC-H q05 in small: the nation [k] comes from the loop on [y], its region
       is looked up and selected by name below the loop on the line items [l] *)
    Definition pretest_ex_q05_loop (s body:nnrc) : nnrc :=
      flatten_for "l" (dot "ls" (V "y")) (flatten_for "x" s body).

    Definition pretest_ex_q05 (s body:nnrc) : nnrc :=
      flatten_for "y" (C "T")
        (NNRCEither (dot "k" (V "y"))
                    "k" (pretest_ex_q05_loop s body) "w" empty).

    Definition pretest_ex_q05_guarded (p s body:nnrc) : nnrc :=
      flatten_for "y" (C "T")
        (NNRCEither (dot "k" (V "y"))
                    "k" (NNRCIf p (pretest_ex_q05_loop s body) empty)
                    "w" empty).

    Definition pretest_ex_q05_selection : nnrc :=
      lookup "b" (lookup "a" (C "R") (left_ (V "k"))) asia.

    (* a selection with no test in the body: it must not be empty *)
    Example pretest_q05 :
      tfor_pretest_fun
        (pretest_ex_q05 pretest_ex_q05_selection (bag (V "x")))
      = pretest_ex_q05_guarded (not_empty pretest_ex_q05_selection)
                               pretest_ex_q05_selection (bag (V "x")).
    Proof. reflexivity. Qed.

    Example pretest_q05_twice :
      let e := pretest_ex_q05 pretest_ex_q05_selection (bag (V "x")) in
      tfor_pretest_fun (tfor_pretest_fun e) = tfor_pretest_fun e.
    Proof. reflexivity. Qed.

    (* a lookup by a variable is a join: nothing *)
    Example pretest_lookup_variable :
      let e := pretest_ex_q05 (lookup "a" (C "R") (left_ (V "k")))
                              (bag (V "x")) in
      tfor_pretest_fun e = e.
    Proof. reflexivity. Qed.

    (* a single lookup by a constant *)
    Example pretest_lookup_constant :
      let s := lookup "a" (dot "rs" (V "k")) asia in
      tfor_pretest_fun (pretest_ex_q05 s (bag (V "x")))
      = pretest_ex_q05_guarded (not_empty s) s (bag (V "x")).
    Proof. reflexivity. Qed.

    (* a test of the body is preferred to the test of the collection *)
    Example pretest_lookup_body_test :
      let body := NNRCIf (name_is "k" "A") (bag (V "x")) empty in
      tfor_pretest_fun (pretest_ex_q05 pretest_ex_q05_selection body)
      = pretest_ex_q05_guarded
          (exists_in "x" pretest_ex_q05_selection (name_is "k" "A"))
          pretest_ex_q05_selection body.
    Proof. reflexivity. Qed.

  End examples.

End NNRCPretest.
