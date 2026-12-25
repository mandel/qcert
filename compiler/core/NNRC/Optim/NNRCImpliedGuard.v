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

(** A test that a loop is not empty is removed when the expression it guards
    can only produce something if that loop is not empty:

    if not (count(f') <= 0) then a else {}   ~>   a

    where [a] is the empty bag whenever [f'] is. This is the case of the SQL
    predicate [x IN (subquery)], compiled to a test that the subquery is not
    empty around a test that the subquery contains [x]: as long as the outer
    test is there the subquery is computed in full. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import TNNRCEq.
Require Import OptimizerStep.

Section NNRCImpliedGuard.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** [b] not empty implies [b'] not empty: the same tests, any singleton. *)
    Fixpoint guard_body (b b':nnrc) : bool :=
      match b, b' with
      | NNRCIf c b1 (NNRCConst (dcoll nil)), NNRCIf c' b1' (NNRCConst (dcoll nil)) =>
        if nnrc_eqdec c c' then guard_body b1 b1' else false
      | NNRCUnop OpBag _, NNRCUnop OpBag _ => true
      | _, _ => false
      end.

    (** No variable of [l] is in [fv]. *)
    Definition guard_disjoint (l fv:list var) : bool :=
      forallb (fun v => if in_dec string_dec v fv then false else true) l.

    (** A let at the top of the body is read as its inlined form. *)
    Definition guard_loop_body (b b':nnrc) : bool :=
      match b with
      | NNRCLet y d b1 =>
        if guard_disjoint (nnrc_bound_vars b1) (nnrc_free_vars d)
        then guard_body (nnrc_subst b1 y d) b'
        else false
      | _ => guard_body b b'
      end.

    (** [f] not empty implies [f'] not empty. *)
    Definition guard_loop (f f':nnrc) : bool :=
      if nnrc_eqdec f f' then true else
        match f, f' with
        | NNRCUnop OpFlatten (NNRCFor x s b), NNRCUnop OpFlatten (NNRCFor x' s' b') =>
          if string_dec x x'
          then if nnrc_eqdec s s' then guard_loop_body b b' else false
          else false
        | _, _ => false
        end.

    (** The loop that the guard tests for non-emptiness. *)
    Definition guard_tested (g:nnrc) : option nnrc :=
      match g with
      | NNRCUnop OpNeg (NNRCBinop OpLe (NNRCUnop OpCount f') (NNRCConst (dnat Z0))) => Some f'
      | NNRCBinop OpLt (NNRCConst (dnat Z0)) (NNRCUnop OpCount f') => Some f'
      | _ => None
      end.

    (** The binder [x] does not hide a variable of [fv]. *)
    Definition guard_fresh (x:var) (fv:list var) : bool :=
      if in_dec string_dec x fv then false else true.

    (** [c] true implies [f'] not empty; [fv]: the free variables of [f']. *)
    Fixpoint guard_cond (fv:list var) (f' c:nnrc) : bool :=
      match c with
      | NNRCConst (dbool false) => true
      | NNRCBinop OpContains _ f => guard_loop f f'
      | NNRCBinop OpAnd a b => guard_cond fv f' a || guard_cond fv f' b
      | NNRCIf a b d =>
        (guard_cond fv f' a || guard_cond fv f' b) && guard_cond fv f' d
      | NNRCEither _ xl l xr r =>
        guard_fresh xl fv && guard_fresh xr fv
        && guard_cond fv f' l && guard_cond fv f' r
      | NNRCLet x _ b => guard_fresh x fv && guard_cond fv f' b
      | _ => false
      end.

    (** [f'] empty implies [e] empty. *)
    Fixpoint guard_empty (fv:list var) (f' e:nnrc) : bool :=
      match e with
      | NNRCConst (dcoll nil) => true
      | NNRCIf c a b =>
        (guard_cond fv f' c || guard_empty fv f' a) && guard_empty fv f' b
      | NNRCUnop OpFlatten (NNRCFor x _ b) =>
        guard_fresh x fv && guard_empty fv f' b
      | NNRCEither _ xl l xr r =>
        guard_fresh xl fv && guard_fresh xr fv
        && guard_empty fv f' l && guard_empty fv f' r
      | NNRCLet x _ b => guard_fresh x fv && guard_empty fv f' b
      | _ => false
      end.

    Definition tif_implied_guard_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCIf g a (NNRCConst (dcoll nil)) =>
        match guard_tested g with
        | Some f' => if guard_empty (nnrc_free_vars f') f' a then a else e
        | None => e
        end
      | _ => e
      end.

  End rewrite.

  (** ** Correctness *)

  (** What the rewrite relies on holds for evaluation without types: the
      types only say that the expressions that are removed do evaluate. *)
  Section semantics.
    Context {fruntime:foreign_runtime}.
    Context (h:list (string*string)) (cenv:bindings).

    Local Notation ev env e := (@nnrc_eval _ h cenv env e).
    Local Notation cev env e :=
      (@nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e)).

    Lemma guard_body_correct b : forall b' env r,
      guard_body b b' = true ->
      cev env b = Some (dcoll r) ->
      cev env b' = Some (dcoll nil) ->
      r = nil.
    Proof.
      induction b; intros b' env r gb eb eb'; try discriminate gb.
      - (* bag *)
        destruct u; try discriminate gb.
        destruct b'; try discriminate gb.
        destruct u; try discriminate gb.
        simpl in eb'.
        apply some_olift in eb'; destruct eb' as [d ? eqq].
        discriminate eqq.
      - (* if *)
        destruct b3; try discriminate gb.
        destruct d; try discriminate gb.
        destruct l; try discriminate gb.
        destruct b' as [ | | | | | | | c' b1' e' | | ]; try discriminate gb.
        destruct e' as [ | | d' | | | | | | | ]; try discriminate gb.
        destruct d' as [ | | | | | l' | | | | | ]; try discriminate gb.
        destruct l'; try discriminate gb.
        simpl in gb.
        destruct (nnrc_eqdec b1 c') as [eqc| ]; try discriminate gb.
        red in eqc; subst c'.
        simpl in eb, eb'.
        destruct (cev env b1) as [dc| ]; try discriminate eb.
        destruct dc; try discriminate eb.
        destruct b.
        + eapply IHb2; eauto.
        + inversion eb; reflexivity.
    Qed.

    Lemma guard_loop_body_correct b b' env l :
      guard_loop_body b b' = true ->
      cev env b = Some (dcoll l) ->
      cev env b' = Some (dcoll nil) ->
      l = nil.
    Proof.
      unfold guard_loop_body.
      destruct b; try apply guard_body_correct.
      rename v into y, b1 into d, b2 into b1.
      case_eq (guard_disjoint (nnrc_bound_vars b1) (nnrc_free_vars d));
        intros disj gb eb eb'; try discriminate gb.
      simpl in eb.
      case_eq (cev env d); [intros dd ed | intros ed]; rewrite ed in eb;
        try discriminate eb.
      eapply guard_body_correct; eauto.
      assert (disj':disjoint (nnrc_bound_vars b1) (nnrc_free_vars d)).
      { intros v inb inf.
        unfold guard_disjoint in disj; rewrite forallb_forall in disj.
        specialize (disj v inb).
        destruct (in_dec string_dec v (nnrc_free_vars d)); [discriminate|tauto]. }
      pose proof (@nnrc_eval_cons_subst_disjoint _ h cenv b1 d env y dd disj' ed)
        as eqq.
      unfold nnrc_eval in eqq.
      rewrite <- eqq; trivial.
    Qed.

    (** Flattening the results of a loop over [c] gives nothing, if each
        iteration of a loop that flattens to nothing bounds it. *)
    Lemma guard_flatten_loop (g g':data -> option data) c : forall ls ls' r,
      (forall d v, g d = Some (dcoll v) -> g' d = Some (dcoll nil) -> v = nil) ->
      lift_map g c = Some ls ->
      oflatten ls = Some r ->
      lift_map g' c = Some ls' ->
      oflatten ls' = Some nil ->
      r = nil.
    Proof.
      induction c as [|a c IHc]; simpl; intros ls ls' r gg eg fl eg' fl'.
      - inversion eg; subst ls; inversion fl; reflexivity.
      - destruct (g a) as [da| ] eqn:ea; try discriminate eg.
        apply some_lift in eg; destruct eg as [lr elr ?]; subst ls.
        destruct (g' a) as [da'| ] eqn:ea'; try discriminate eg'.
        apply some_lift in eg'; destruct eg' as [lr' elr' ?]; subst ls'.
        unfold oflatten in fl, fl'; simpl in fl, fl'.
        destruct da as [| | | | | va | | | | | ]; try discriminate fl.
        destruct da' as [| | | | | va' | | | | | ]; try discriminate fl'.
        apply some_lift in fl; destruct fl as [rr err ?]; subst r.
        apply some_lift in fl'; destruct fl' as [rr' err' eqn'].
        symmetry in eqn'; apply app_eq_nil in eqn'; destruct eqn'; subst.
        rewrite (gg a va ea ea'); simpl.
        eapply IHc; eauto.
    Qed.

    (** A loop whose iterations all give the empty bag is empty. *)
    Lemma guard_flatten_nil (g:data -> option data) c : forall ls r,
      (forall d v, g d = Some v -> v = dcoll nil) ->
      lift_map g c = Some ls ->
      oflatten ls = Some r ->
      r = nil.
    Proof.
      induction c as [|a c IHc]; simpl; intros ls r gg eg fl.
      - inversion eg; subst ls; inversion fl; reflexivity.
      - destruct (g a) as [da| ] eqn:ea; try discriminate eg.
        apply some_lift in eg; destruct eg as [lr elr ?]; subst ls.
        rewrite (gg a da ea) in fl.
        unfold oflatten in fl; simpl in fl.
        apply some_lift in fl; destruct fl as [rr err ?]; subst r; simpl.
        eapply IHc; eauto.
    Qed.

    Lemma guard_flatten_for_inv env x s b l :
      cev env (NNRCUnop OpFlatten (NNRCFor x s b)) = Some (dcoll l) ->
      exists c ls,
        cev env s = Some (dcoll c)
        /\ lift_map (fun d => cev ((x,d)::env) b) c = Some ls
        /\ oflatten ls = Some l.
    Proof.
      simpl; intros eqq.
      destruct (cev env s) as [ds| ]; try discriminate eqq.
      destruct ds as [| | | | | c | | | | | ]; try discriminate eqq.
      apply some_olift in eqq; destruct eqq as [dl eqq eql].
      apply some_lift in eqq; destruct eqq as [ls els ?]; subst dl.
      symmetry in eql; simpl in eql.
      apply some_lift in eql; destruct eql as [r er eqr].
      inversion eqr; subst r.
      exists c, ls; auto.
    Qed.

    Lemma guard_loop_correct f f' env l :
      guard_loop f f' = true ->
      cev env f = Some (dcoll l) ->
      cev env f' = Some (dcoll nil) ->
      l = nil.
    Proof.
      unfold guard_loop.
      destruct (nnrc_eqdec f f') as [eqq|neq].
      - red in eqq; subst f'.
        intros _ ef ef'.
        rewrite ef in ef'; inversion ef'; reflexivity.
      - destruct f; try discriminate.
        destruct u; try discriminate.
        destruct f; try discriminate.
        destruct f'; try discriminate.
        destruct u; try discriminate.
        destruct f'; try discriminate.
        rename v into x, f1 into s, f2 into b, v0 into x', f'1 into s', f'2 into b'.
        destruct (string_dec x x'); try discriminate.
        subst x'.
        destruct (nnrc_eqdec s s') as [eqs| ]; try discriminate.
        red in eqs; subst s'.
        intros gb ef ef'.
        apply guard_flatten_for_inv in ef.
        apply guard_flatten_for_inv in ef'.
        destruct ef as [c [ls [es [em fl]]]].
        destruct ef' as [c' [ls' [es' [em' fl']]]].
        rewrite es in es'; inversion es'; subst c'.
        refine (guard_flatten_loop _ _ c ls ls' l _ em fl em' fl').
        intros d v eb eb'.
        eapply guard_loop_body_correct; eauto.
    Qed.

    Lemma guard_fresh_agree fv x d (env0 env:bindings) :
      guard_fresh x fv = true ->
      lookup_equiv_on fv env0 env ->
      lookup_equiv_on fv env0 ((x,d)::env).
    Proof.
      unfold guard_fresh; intros fr ag v inn; simpl.
      destruct (string_eqdec v x) as [eqq|neq].
      - red in eqq; subst v.
        destruct (in_dec string_dec x fv); [discriminate|tauto].
      - apply ag; trivial.
    Qed.

    (** The environment of the guard, and one reached below binders from it,
        agree on the free variables of the tested loop. *)
    Section walk.
      Context (f':nnrc) (env0:bindings).
      Context (empty_f' : cev env0 f' = Some (dcoll nil)).

      Local Notation fv := (nnrc_free_vars f').

      Lemma guard_tested_empty env :
        lookup_equiv_on fv env0 env ->
        cev env f' = Some (dcoll nil).
      Proof.
        intros ag.
        rewrite <- empty_f'; symmetry.
        apply nnrc_core_eval_lookup_equiv_on.
        rewrite <- nnrc_to_nnrc_base_free_vars_same; trivial.
      Qed.

      Lemma guard_cond_correct c : forall env,
        guard_cond fv f' c = true ->
        lookup_equiv_on fv env0 env ->
        cev env c <> Some (dbool true).
      Proof.
        induction c; intros env gc ag ec; try discriminate gc.
        - (* const *)
          destruct d; try discriminate gc.
          destruct b; try discriminate gc.
          discriminate ec.
        - (* binop *)
          destruct b; try discriminate gc; simpl in gc, ec.
          + (* and *)
            destruct (cev env c1) as [d1| ] eqn:e1; try discriminate ec.
            destruct (cev env c2) as [d2| ] eqn:e2; try discriminate ec.
            simpl in ec; unfold unbdata in ec.
            destruct d1; try discriminate ec.
            destruct d2; try discriminate ec.
            inversion ec as [ands].
            apply Bool.andb_true_iff in ands; destruct ands; subst.
            apply Bool.orb_true_iff in gc; destruct gc as [gc|gc].
            * apply (IHc1 env); trivial.
            * apply (IHc2 env); trivial.
          + (* contains *)
            destruct (cev env c1) as [d1| ] eqn:e1; try discriminate ec.
            destruct (cev env c2) as [d2| ] eqn:e2; try discriminate ec.
            simpl in ec; unfold ondcoll in ec.
            destruct d2; try discriminate ec.
            assert (l = nil)
              by (eapply guard_loop_correct; eauto using guard_tested_empty).
            subst l.
            simpl in ec; discriminate ec.
        - (* let *)
          simpl in gc, ec.
          apply Bool.andb_true_iff in gc; destruct gc as [fr gc].
          destruct (cev env c1) as [d1| ]; try discriminate ec.
          apply (IHc2 ((v,d1)::env)); auto using guard_fresh_agree.
        - (* if *)
          simpl in gc, ec.
          apply Bool.andb_true_iff in gc; destruct gc as [gab gd].
          destruct (cev env c1) as [d1| ] eqn:e1; try discriminate ec.
          destruct d1; try discriminate ec.
          destruct b.
          + apply Bool.orb_true_iff in gab; destruct gab as [ga|gb].
            * apply (IHc1 env); trivial.
            * apply (IHc2 env); trivial.
          + apply (IHc3 env); trivial.
        - (* either *)
          simpl in gc, ec.
          apply Bool.andb_true_iff in gc; destruct gc as [gc gr].
          apply Bool.andb_true_iff in gc; destruct gc as [gc gl].
          apply Bool.andb_true_iff in gc; destruct gc as [frl frr].
          destruct (cev env c1) as [d1| ]; try discriminate ec.
          destruct d1; try discriminate ec.
          + apply (IHc2 ((v,d1)::env)); auto using guard_fresh_agree.
          + apply (IHc3 ((v0,d1)::env)); auto using guard_fresh_agree.
      Qed.

      Definition guard_empty_spec (e:nnrc) : Prop :=
        forall env d,
          guard_empty fv f' e = true ->
          lookup_equiv_on fv env0 env ->
          cev env e = Some d ->
          d = dcoll nil.

      (* the second part is for the body of a flattened loop, which is reached
         two constructors down *)
      Lemma guard_empty_correct_aux e :
        guard_empty_spec e
        /\ match e with
           | NNRCFor _ _ b => guard_empty_spec b
           | _ => True
           end.
      Proof.
        induction e;
          try (split; [intros ? ? ge; discriminate ge | exact I]).
        - (* const *)
          split; [|exact I].
          intros env r ge ag ec.
          destruct d; try discriminate ge.
          destruct l; try discriminate ge.
          simpl in ec; inversion ec; reflexivity.
        - (* unop *)
          split; [|exact I].
          intros env d ge ag ec.
          destruct u; try discriminate ge.
          destruct e; try discriminate ge.
          destruct IHe as [_ IHb]; simpl in IHb.
          rename v into x, e1 into s, e2 into b.
          simpl in ge.
          apply Bool.andb_true_iff in ge; destruct ge as [fr ge].
          assert (exists l, d = dcoll l) as [l ?].
          { simpl in ec.
            apply some_olift in ec; destruct ec as [dl _ ec].
            symmetry in ec; simpl in ec; destruct dl; try discriminate ec.
            apply some_lift in ec; destruct ec; eauto. }
          subst d.
          apply guard_flatten_for_inv in ec.
          destruct ec as [c [ls [es [em fl]]]].
          f_equal.
          refine (guard_flatten_nil _ c ls l _ em fl).
          intros dx v eb.
          apply (IHb ((x,dx)::env)); eauto using guard_fresh_agree.
        - (* let *)
          split; [|exact I].
          destruct IHe2 as [IHb _].
          intros env d ge ag ec.
          simpl in ge, ec.
          apply Bool.andb_true_iff in ge; destruct ge as [fr ge].
          destruct (cev env e1) as [d1| ]; try discriminate ec.
          apply (IHb ((v,d1)::env)); auto using guard_fresh_agree.
        - (* for *)
          split; [intros ? ? ge; discriminate ge | ].
          apply IHe2.
        - (* if *)
          split; [|exact I].
          destruct IHe2 as [IHa _].
          destruct IHe3 as [IHb _].
          intros env d ge ag ec.
          simpl in ge, ec.
          apply Bool.andb_true_iff in ge; destruct ge as [gca gb].
          destruct (cev env e1) as [dc| ] eqn:econd; try discriminate ec.
          destruct dc; try discriminate ec.
          destruct b.
          + apply Bool.orb_true_iff in gca; destruct gca as [gc|ga].
            * elim (guard_cond_correct _ _ gc ag econd).
            * apply (IHa env); trivial.
          + apply (IHb env); trivial.
        - (* either *)
          split; [|exact I].
          destruct IHe2 as [IHl _].
          destruct IHe3 as [IHr _].
          intros env d ge ag ec.
          simpl in ge, ec.
          apply Bool.andb_true_iff in ge; destruct ge as [ge gr].
          apply Bool.andb_true_iff in ge; destruct ge as [ge gl].
          apply Bool.andb_true_iff in ge; destruct ge as [frl frr].
          destruct (cev env e1) as [d1| ]; try discriminate ec.
          destruct d1; try discriminate ec.
          + apply (IHl ((v,d1)::env)); auto using guard_fresh_agree.
          + apply (IHr ((v0,d1)::env)); auto using guard_fresh_agree.
      Qed.

      Lemma guard_empty_correct e : guard_empty_spec e.
      Proof.
        apply guard_empty_correct_aux.
      Qed.

    End walk.

    Lemma guard_tested_false g f' env :
      guard_tested g = Some f' ->
      cev env g = Some (dbool false) ->
      cev env f' = Some (dcoll nil).
    Proof.
      (* a count that is not above zero is the count of the empty bag *)
      assert (count:forall e,
                 olift (unary_op_eval h OpCount) (cev env e) = Some (dnat 0) ->
                 cev env e = Some (dcoll nil)).
      { intros e eqq.
        apply some_olift in eqq; destruct eqq as [d eqd eqc].
        rewrite eqd.
        symmetry in eqc; simpl in eqc.
        destruct d; try discriminate eqc.
        destruct l; [reflexivity|discriminate eqc]. }
      destruct g; try discriminate.
      - (* 0 < count *)
        destruct b; try discriminate.
        destruct g1; try discriminate.
        destruct d; try discriminate.
        destruct z; try discriminate.
        destruct g2; try discriminate.
        destruct u; try discriminate.
        simpl; intros eqq ec; inversion eqq; subst g2; clear eqq.
        apply count.
        destruct (cev env f') as [d| ]; try discriminate ec.
        simpl in ec |- *.
        destruct d; try discriminate ec.
        destruct l; [reflexivity|discriminate ec].
      - (* not (count <= 0) *)
        destruct u; try discriminate.
        destruct g; try discriminate.
        destruct b; try discriminate.
        destruct g1; try discriminate.
        destruct u; try discriminate.
        destruct g2; try discriminate.
        destruct d; try discriminate.
        destruct z; try discriminate.
        simpl; intros eqq ec; inversion eqq; subst g1; clear eqq.
        apply count.
        destruct (cev env f') as [d| ]; try discriminate ec.
        simpl in ec |- *.
        destruct d; try discriminate ec.
        destruct l; [reflexivity|discriminate ec].
    Qed.

  End semantics.

  Section correctness.
    Context {model:basic_model}.

    Lemma tif_implied_guard_arrow (g a f':nnrc) :
      guard_tested g = Some f' ->
      guard_empty (nnrc_free_vars f') f' a = true ->
      tnnrc_rewrites_to (NNRCIf g a (NNRCConst (dcoll nil))) a.
    Proof.
      intros tested empty τcenv τenv τout ty.
      unfold nnrc_type in ty; simpl in ty; invcs ty.
      split; [assumption| ].
      intros cenv env bc be.
      match goal with
      | [Hg:nnrc_core_type _ _ (nnrc_to_nnrc_base g) _,
         Ha:nnrc_core_type _ _ (nnrc_to_nnrc_base a) _ |- _] =>
        rename Hg into tyg, Ha into tya
      end.
      destruct (@typed_nnrc_core_yields_typed_data _ _ _ cenv env _ _ bc be tyg)
        as [dg [evg dtg]].
      apply data_type_Bool_inv in dtg.
      destruct dtg as [b ?]; subst dg.
      unfold nnrc_eval; simpl.
      rewrite evg.
      destruct b; trivial.
      destruct (@typed_nnrc_core_yields_typed_data _ _ _ cenv env _ _ bc be tya)
        as [da [eva _]].
      rewrite eva.
      simpl; f_equal; symmetry.
      pose proof (guard_tested_false _ _ _ _ _ tested evg) as empty_f'.
      apply (guard_empty_correct brand_relation_brands cenv f' env empty_f' a env);
        trivial.
      intros v _; reflexivity.
    Qed.

    Lemma tif_implied_guard_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tif_implied_guard_fun e).
    Proof.
      destruct e; try reflexivity.
      destruct e3; try reflexivity.
      destruct d; try reflexivity.
      destruct l; try reflexivity.
      simpl.
      case_eq (guard_tested e1); [intros f' tested | intros _; reflexivity].
      case_eq (guard_empty (nnrc_free_vars f') f' e2); intros empty;
        [|reflexivity].
      eapply tif_implied_guard_arrow; eauto.
    Qed.

  End correctness.

  (** ** The optimizer step *)

  Definition tif_implied_guard_step {fruntime:foreign_runtime}
    := mkOptimizerStep
         "if/implied guard" (* name *)
         "Remove the test that a loop is not empty around an expression that is empty when the loop is" (* description *)
         "tif_implied_guard_fun" (* lemma name *)
         tif_implied_guard_fun (* lemma *).

  Definition tif_implied_guard_step_correct {model:basic_model}
    := mkOptimizerStepModel tif_implied_guard_step tif_implied_guard_fun_correctness.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Local Notation V x := (NNRCVar x).
    Local Notation C x := (NNRCGetConstant x).
    Local Notation dot a e := (NNRCUnop (OpDot a) e).
    Local Notation rec1 a e := (NNRCUnop (OpRec a) e).
    Local Notation empty := (NNRCConst (dcoll nil)).
    Local Notation bag e := (NNRCUnop OpBag e).
    Local Notation unit_bag := (NNRCUnop OpBag (NNRCConst dunit)).
    Local Notation flatten_for x s b := (NNRCUnop OpFlatten (NNRCFor x s b)).
    Local Notation contains x f := (NNRCBinop OpContains x f).
    Local Notation and_ a b := (NNRCBinop OpAnd a b).
    Local Notation not_empty f :=
      (NNRCUnop OpNeg
                (NNRCBinop OpLe (NNRCUnop OpCount f) (NNRCConst (dnat 0%Z)))).

    (* TPC-H q18 in small *)
    Definition guard_ex_cond (g:nnrc) : nnrc :=
      NNRCBinop OpLt (NNRCConst (dnat 300%Z)) (dot "sum" g).

    (* the loop that the outer test is about *)
    Definition guard_ex_tested : nnrc :=
      flatten_for "g" (C "G")
        (NNRCIf (guard_ex_cond (dot "p" (V "g"))) unit_bag empty).

    (* the loop of the membership test *)
    Definition guard_ex_member : nnrc :=
      flatten_for "g" (C "G")
        (NNRCLet "t" (dot "p" (V "g"))
                 (NNRCIf (guard_ex_cond (V "t"))
                         (bag (rec1 "f" (dot "key" (V "t"))))
                         empty)).

    Definition guard_ex_test (k:nnrc) : nnrc :=
      contains (rec1 "f" k) guard_ex_member.

    Definition guard_ex_body : nnrc :=
      NNRCIf (and_ (and_ (NNRCEither (dot "o" (V "r"))
                                     "n" (NNRCConst (dbool false))
                                     "k" (NNRCIf (guard_ex_test (V "k"))
                                                 (NNRCConst (dbool true))
                                                 (NNRCConst (dbool false))))
                         (V "A"))
                   (V "B"))
             (bag (V "r")) empty.

    (* the outer test is removed *)
    Example guard_q18 :
      tif_implied_guard_fun (NNRCIf (not_empty guard_ex_tested) guard_ex_body empty)
      = guard_ex_body.
    Proof. reflexivity. Qed.

    (* the guarded expression is a nest of loops and null tests *)
    Definition guard_ex_nest : nnrc :=
      flatten_for "y" (C "T")
        (NNRCEither (dot "a" (V "y"))
                    "k" (NNRCIf (guard_ex_test (V "k")) (bag (V "y")) empty)
                    "w" empty).

    Example guard_nest :
      tif_implied_guard_fun (NNRCIf (not_empty guard_ex_tested) guard_ex_nest empty)
      = guard_ex_nest.
    Proof. reflexivity. Qed.

    (* the guard written [0 < count f'] *)
    Example guard_lt :
      tif_implied_guard_fun
        (NNRCIf (NNRCBinop OpLt (NNRCConst (dnat 0%Z))
                           (NNRCUnop OpCount guard_ex_tested))
                guard_ex_body empty)
      = guard_ex_body.
    Proof. reflexivity. Qed.

    (* the two loops do not take the same test *)
    Example guard_other_test :
      let f' := flatten_for "g" (C "G")
                  (NNRCIf (guard_ex_cond (dot "q" (V "g"))) unit_bag empty) in
      let e := NNRCIf (not_empty f') guard_ex_body empty in
      tif_implied_guard_fun e = e.
    Proof. reflexivity. Qed.

    (* the two loops are not over the same collection *)
    Example guard_other_collection :
      let f' := flatten_for "g" (C "H")
                  (NNRCIf (guard_ex_cond (dot "p" (V "g"))) unit_bag empty) in
      let e := NNRCIf (not_empty f') guard_ex_body empty in
      tif_implied_guard_fun e = e.
    Proof. reflexivity. Qed.

    (* a loop of the guarded expression rebinds a free variable of [f']: the
       membership test is then about another collection *)
    Example guard_rebound :
      let f' := flatten_for "g" (V "s")
                  (NNRCIf (guard_ex_cond (V "g")) unit_bag empty) in
      let e := NNRCIf (not_empty f')
                 (flatten_for "s" (C "T")
                    (NNRCIf (contains (V "k") f') (bag (V "s")) empty))
                 empty in
      tif_implied_guard_fun e = e.
    Proof. reflexivity. Qed.

    (* the same without the rebinding *)
    Example guard_not_rebound :
      let f' := flatten_for "g" (V "s")
                  (NNRCIf (guard_ex_cond (V "g")) unit_bag empty) in
      let a := flatten_for "y" (C "T")
                 (NNRCIf (contains (V "k") f') (bag (V "y")) empty) in
      tif_implied_guard_fun (NNRCIf (not_empty f') a empty) = a.
    Proof. reflexivity. Qed.

    (* an [else] branch on the way is not the empty bag *)
    Example guard_else_not_empty :
      let e := NNRCIf (not_empty guard_ex_tested)
                 (flatten_for "y" (C "T")
                    (NNRCIf (guard_ex_test (V "y")) (bag (V "y")) (bag (V "y"))))
                 empty in
      tif_implied_guard_fun e = e.
    Proof. reflexivity. Qed.

    (* the membership test is under an [or] *)
    Example guard_or :
      let e := NNRCIf (not_empty guard_ex_tested)
                 (NNRCIf (NNRCBinop OpOr (guard_ex_test (V "k")) (V "A"))
                         (bag (V "r")) empty)
                 empty in
      tif_implied_guard_fun e = e.
    Proof. reflexivity. Qed.

    (* no membership test *)
    Example guard_no_member :
      let e := NNRCIf (not_empty guard_ex_tested)
                 (NNRCIf (V "G") (bag (V "r")) empty)
                 empty in
      tif_implied_guard_fun e = e.
    Proof. reflexivity. Qed.

    Example guard_q18_twice :
      tif_implied_guard_fun
        (tif_implied_guard_fun
           (NNRCIf (not_empty guard_ex_tested) guard_ex_body empty))
      = guard_ex_body.
    Proof. reflexivity. Qed.

  End examples.

End NNRCImpliedGuard.
