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

(* A phase of NRAEnv rewrites proved for the untyped equivalence [nraenv_eq],
   to be run before a type checker: the typed optimizer (NRAEnvOptimizer.v)
   says nothing about a plan that has no type. A GroupBy whose keys are not
   sorted has no type, so the phase sorts them. Some templates of the SQL
   translation have no type as written either, and the phase applies the
   rewrites of the typed optimizer that change them, proved here from the
   untyped laws of NRAEnvRewrite.v.

   The existing [run_phases] keeps a rewritten plan only when a cost strictly
   decreases, and sorting keys does not change the size of a plan. This phase
   therefore applies its steps a fixed number of times, with no cost test.
   The number of passes is thus bounded, and no step can rewrite its own
   output forever. *)

Require Import String.
Require Import List.
Require Import Equivalence.
Require Import Morphisms.
Require Import Setoid.
Require Import EquivDec.
Require Import Utils.
Require Import DataRuntime.
Require Import cNRAEnv.
Require Import cNRAEnvEq.
Require Import cNRAEnvIgnore.
Require Import NRAEnv.
Require Import NRAEnvEq.
Require Import NRAEnvIgnore.
Require Import NRAEnvSize.
Require Import NRAEnvRewrite.
Require Import NRAEnvOptimizer.

Import ListNotations.
Local Open Scope list_scope.

Section NRAEnvUntypedOptimizer.
  Local Open Scope nraenv_scope.

  Context {fruntime:foreign_runtime}.

  Lemma nraenv_map_deep_untyped_correctness (f:nraenv -> nraenv) :
    (forall a, nraenv_eq a (f a)) ->
    forall a, nraenv_eq a (nraenv_map_deep f a).
  Proof.
    intros Hf a.
    induction a; simpl; (etransitivity; [ | apply Hf]);
      try rewrite <- IHa; try rewrite <- IHa1;
      try rewrite <- IHa2; try rewrite <- IHa3;
      reflexivity.
  Qed.

  (** * Sorting the keys of a GroupBy *)

  (* The order (and function) used for the domain of record types *)
  Definition groupby_sort_keys (sl:list string) : list string :=
    insertion_sort ODT_lt_dec sl.

  Lemma groupby_sort_keys_equivlist (sl:list string) :
    equivlist (groupby_sort_keys sl) sl.
  Proof.
    apply insertion_sort_trich_equiv.
    apply trichotemy.
  Qed.

  Lemma groupby_sort_keys_sorted (sl:list string) :
    is_list_sorted ODT_lt_dec (groupby_sort_keys sl) = true.
  Proof.
    apply insertion_sort_is_list_sorted.
  Qed.

  (* What the typing rule of GroupBy asks of the keys *)
  Lemma groupby_sort_keys_sublist (sl dom:list string) :
    is_list_sorted ODT_lt_dec dom = true ->
    incl sl dom ->
    sublist (groupby_sort_keys sl) dom.
  Proof.
    intros Hdom Hincl.
    apply Sorted_incl_sublist.
    - apply insertion_sort_Sorted.
    - exact (proj1 (is_list_sorted_Sorted_iff _ _) Hdom).
    - intros x Hx.
      apply Hincl.
      apply groupby_sort_keys_equivlist; exact Hx.
  Qed.

  Lemma rec_project_equivlist_eq (sl1 sl2:list string) :
    equivlist sl1 sl2 ->
    unary_op_eq (OpRecProject sl1) (OpRecProject sl2).
  Proof.
    intros Heq h x _.
    destruct x; simpl; trivial.
    rewrite (rproject_equivlist _ _ _ Heq).
    reflexivity.
  Qed.

  Lemma nraenv_groupby_equivlist (g:string) (sl1 sl2:list string) (e:nraenv) :
    equivlist sl1 sl2 ->
    nraenv_eq (NRAEnvGroupBy g sl1 e) (NRAEnvGroupBy g sl2 e).
  Proof.
    intros Heq.
    apply nraenv_eq_nraenv_core_eq; simpl.
    unfold macro_cNRAEnvGroupBy, macro_cNRAEnvProject.
    rewrite (rec_project_equivlist_eq _ _ Heq).
    reflexivity.
  Qed.

  Definition groupby_sort_keys_fun (p:nraenv) : nraenv :=
    match p with
    | NRAEnvGroupBy g sl e => NRAEnvGroupBy g (groupby_sort_keys sl) e
    | _ => p
    end.

  Lemma groupby_sort_keys_fun_correctness (p:nraenv) :
    nraenv_eq p (groupby_sort_keys_fun p).
  Proof.
    destruct p; try reflexivity.
    apply nraenv_groupby_equivlist.
    symmetry; apply groupby_sort_keys_equivlist.
  Qed.

  Lemma groupby_sort_keys_fun_sorted (p:nraenv) g sl e :
    groupby_sort_keys_fun p = NRAEnvGroupBy g sl e ->
    is_list_sorted ODT_lt_dec sl = true.
  Proof.
    destruct p; simpl; intros H; inversion H.
    apply groupby_sort_keys_sorted.
  Qed.

  Example groupby_sort_keys_fun_ex :
    groupby_sort_keys_fun (NRAEnvGroupBy "g" ["b"; "a"]%string NRAEnvID)
    = NRAEnvGroupBy "g" ["a"; "b"]%string NRAEnvID.
  Proof.
    reflexivity.
  Qed.

  (** * Lemmas used by the steps below *)

  (* The syntactic tests of the step functions give the side conditions of
     the laws of NRAEnvRewrite.v, which are about nraenv_core *)
  Lemma nraenv_ignores_id_fun_core (p:nraenv) :
    nraenv_ignores_id_fun p = true ->
    nraenv_core_ignores_id (nraenv_to_nraenv_core p).
  Proof.
    intros H.
    apply nraenv_ignores_id_nraenv_core_eq.
    apply nraenv_ignores_id_eq; exact H.
  Qed.

  Lemma nraenv_ignores_env_fun_core (p:nraenv) :
    nraenv_ignores_env_fun p = true ->
    nraenv_core_ignores_env (nraenv_to_nraenv_core p).
  Proof.
    intros H.
    apply nraenv_ignores_env_nraenv_core_eq.
    apply nraenv_ignores_env_eq; exact H.
  Qed.

  Lemma nraenv_equiv_decb_eq (p1 p2:nraenv) :
    equiv_decb p1 p2 = true -> p1 = p2.
  Proof.
    unfold equiv_decb.
    destruct (equiv_dec p1 p2) as [e|e]; [ intros _; exact e | discriminate ].
  Qed.

  (* Applying an operator that ignores ID to a constant changes nothing,
     since a constant never fails. Without types the same is false for an
     arbitrary argument, which can fail where the operator does not. *)
  Lemma app_over_const_ignoreid (q:nraenv_core) (d:data) :
    nraenv_core_ignores_id q ->
    nraenv_core_eq (cNRAEnvApp q (cNRAEnvConst d)) q.
  Proof.
    intros Hq h c dn_c env dn_env x dn_x; simpl.
    apply (nraenv_core_ignores_id_swap q Hq).
  Qed.

  (** * The template rewrites of the typed optimizer, without types *)

  Lemma tnull_binop_share_fun_untyped_correctness (p:nraenv) :
    nraenv_eq p (tnull_binop_share_fun p).
  Proof.
    unfold tnull_binop_share_fun.
    repeat (match goal with
            | [ |- context [match ?q with _ => _ end] ] => is_var q; destruct q
            end; try reflexivity).
    match goal with
    | [ |- context [if ?c then _ else _] ] => destruct c eqn:Hc; [ | reflexivity ]
    end.
    repeat match type of Hc with
           | (_ && _)%bool = true =>
             apply andb_prop in Hc; let Hx := fresh "Hx" in destruct Hc as [Hc Hx]
           end.
    repeat match goal with
           | H : equiv_decb _ _ = true |- _ =>
             apply nraenv_equiv_decb_eq in H; subst
           end.
    apply nraenv_eq_nraenv_core_eq.
    apply null_binop_share; apply nraenv_ignores_id_fun_core; assumption.
  Qed.

  Lemma tbool3_share_fun_untyped_correctness (p:nraenv) :
    nraenv_eq p (tbool3_share_fun p).
  Proof.
    unfold tbool3_share_fun.
    repeat (match goal with
            | [ |- context [match ?q with _ => _ end] ] => is_var q; destruct q
            end; try reflexivity).
    all: match goal with
         | [ |- context [if ?c then _ else _] ] => destruct c eqn:Hc; [ | reflexivity ]
         end.
    all: repeat match type of Hc with
                | (_ && _)%bool = true =>
                  apply andb_prop in Hc; let Hx := fresh "Hx" in destruct Hc as [Hc Hx]
                end.
    all: repeat match goal with
                | H : equiv_decb _ _ = true |- _ =>
                  apply nraenv_equiv_decb_eq in H; subst
                end.
    all: apply nraenv_eq_nraenv_core_eq; apply bool3_share;
      first [ apply nraenv_ignores_id_fun_core; assumption
            | apply nraenv_ignores_env_fun_core; assumption ].
  Qed.

  Lemma tbool3_dead_right_fun_untyped_correctness (p:nraenv) :
    nraenv_eq p (tbool3_dead_right_fun p).
  Proof.
    unfold tbool3_dead_right_fun.
    repeat (match goal with
            | [ |- context [match ?q with _ => _ end] ] => is_var q; destruct q
            end; try reflexivity).
    all: match goal with
         | [ |- context [if ?c then _ else _] ] => destruct c eqn:Hc; [ | reflexivity ]
         end.
    all: repeat match type of Hc with
                | (_ && _)%bool = true =>
                  apply andb_prop in Hc; let Hx := fresh "Hx" in destruct Hc as [Hc Hx]
                end.
    all: repeat match goal with
                | H : equiv_decb _ _ = true |- _ =>
                  apply nraenv_equiv_decb_eq in H; subst
                end.
    all: apply nraenv_eq_nraenv_core_eq; apply bool3_dead_right;
      apply nraenv_ignores_id_fun_core; assumption.
  Qed.

  Lemma teither_app_over_either_const_fun_untyped_correctness (p:nraenv) :
    nraenv_eq p (teither_app_over_either_const_fun p).
  Proof.
    destruct p; try reflexivity.
    destruct p1; try reflexivity.
    destruct p2; try reflexivity.
    destruct p2_1; try reflexivity.
    destruct p2_1_1; try reflexivity.
    destruct p2_1_2; try reflexivity.
    destruct d; try reflexivity; simpl.
    - destruct (nraenv_ignores_id_fun p1_1 && Nat.ltb (nraenv_size p1_1) 3)%bool eqn:H;
        [ | reflexivity ].
      apply andb_prop in H; destruct H as [H _].
      apply nraenv_ignores_id_fun_core in H.
      apply nraenv_eq_nraenv_core_eq; simpl.
      rewrite either_app_over_either_id_app.
      rewrite either_app_over_dleft.
      rewrite (app_over_const_ignoreid _ _ H).
      reflexivity.
    - destruct (nraenv_ignores_id_fun p1_2 && Nat.ltb (nraenv_size p1_2) 3)%bool eqn:H;
        [ | reflexivity ].
      apply andb_prop in H; destruct H as [H _].
      apply nraenv_ignores_id_fun_core in H.
      apply nraenv_eq_nraenv_core_eq; simpl.
      rewrite either_app_over_either_id_app.
      rewrite either_app_over_dright.
      rewrite (app_over_const_ignoreid _ _ H).
      reflexivity.
  Qed.

  (** * The phase *)

  Definition groupby_sort_keys_step
    := mkOptimizerStep
         "groupby/sort keys" (* name *)
         "Sorts the keys of a GroupBy and removes duplicates" (* description *)
         "groupby_sort_keys_fun" (* lemma name *)
         groupby_sort_keys_fun (* lemma *).

  Definition groupby_sort_keys_step_correct
    := mkOptimizerStepModel groupby_sort_keys_step groupby_sort_keys_fun_correctness.

  Definition untyped_tbool3_share_step
    := mkOptimizerStep
         "untyped share/bool3" (* name *)
         "Evaluates the operands of SQL's three-valued AND/OR once, in the environment" (* description *)
         "tbool3_share_fun" (* lemma name *)
         tbool3_share_fun (* lemma *).

  Definition untyped_tbool3_share_step_correct
    := mkOptimizerStepModel untyped_tbool3_share_step tbool3_share_fun_untyped_correctness.

  Definition untyped_tnull_binop_share_step
    := mkOptimizerStep
         "untyped share/null-binop" (* name *)
         "Evaluates the operands of a nullable binary operation once" (* description *)
         "tnull_binop_share_fun" (* lemma name *)
         tnull_binop_share_fun (* lemma *).

  Definition untyped_tnull_binop_share_step_correct
    := mkOptimizerStepModel untyped_tnull_binop_share_step tnull_binop_share_fun_untyped_correctness.

  Definition untyped_tbool3_dead_right_step
    := mkOptimizerStep
         "untyped bool3 dead right" (* name *)
         "Replace the dead Right branch of the SQL AND/OR template by false" (* description *)
         "tbool3_dead_right_fun" (* lemma name *)
         tbool3_dead_right_fun (* lemma *).

  Definition untyped_tbool3_dead_right_step_correct
    := mkOptimizerStepModel untyped_tbool3_dead_right_step tbool3_dead_right_fun_untyped_correctness.

  Definition untyped_teither_app_over_either_const_step
    := mkOptimizerStep
         "untyped either/either const" (* name *)
         "Push an Either through an Either whose other branch is a constant Left/Right" (* description *)
         "teither_app_over_either_const_fun" (* lemma name *)
         teither_app_over_either_const_fun (* lemma *).

  Definition untyped_teither_app_over_either_const_step_correct
    := mkOptimizerStepModel untyped_teither_app_over_either_const_step
                            teither_app_over_either_const_fun_untyped_correctness.

  Definition nraenv_untyped_optim_list : list (@OptimizerStep nraenv)
    := [ untyped_tbool3_share_step
        ; untyped_tnull_binop_share_step
        ; untyped_tbool3_dead_right_step
        ; untyped_teither_app_over_either_const_step
        ; groupby_sort_keys_step ].

  Definition nraenv_untyped_optim_model_list : list (OptimizerStepModel nraenv_eq)
    := [ untyped_tbool3_share_step_correct
        ; untyped_tnull_binop_share_step_correct
        ; untyped_tbool3_dead_right_step_correct
        ; untyped_teither_app_over_either_const_step_correct
        ; groupby_sort_keys_step_correct ].

  Definition nraenv_untyped_optim_model_list_complete
    : optim_model_list_complete nraenv_untyped_optim_list nraenv_untyped_optim_model_list.
  Proof.
    optim_correct_list_complete_prover.
  Defined.

  Definition nraenv_untyped_optim_list_correct
    : optim_list_correct nraenv_eq nraenv_untyped_optim_list
    := optim_list_correct_from_model nraenv_untyped_optim_model_list_complete.

  Lemma nraenv_untyped_optim_list_distinct :
    optim_list_distinct nraenv_untyped_optim_list.
  Proof.
    apply optim_list_distinct_prover.
    vm_compute.
    apply eq_refl.
  Qed.

  (* The number of a phase is the number of times its steps are applied to the
     whole plan ([nraenv_map_deep] applies them to every operator, the
     arguments first).

     The share steps come first, as in the typed optimizer: they no longer
     match once [tbool3_dead_right_fun] has replaced the dead branch.

     No step can grow a plan at each pass, which matters since there is no cost
     test. A share step removes copies of the operands of a template and its
     output does not contain the template it matches ([tbool3_share_fun] puts
     [Env.s1#] and [Env.s2#] in the template it keeps, and refuses to match
     such operands). [tbool3_dead_right_fun] replaces [Right ID] by a constant
     and then no longer matches. [teither_app_over_either_const_fun] only
     copies a branch of size less than 3, which makes the plan strictly
     smaller. Sorting keys is idempotent.

     In both phases one pass rewrites most plans, since a rewrite of an argument
     keeps the operands of an enclosing template equal. A few more passes catch
     the redexes that a rewrite creates at the same operator. *)
  Definition default_nraenv_untyped_optim_phases : optim_phases_config :=
    ("[nraenv] untyped share"%string,
     [optim_step_name untyped_tbool3_share_step
      ; optim_step_name untyped_tnull_binop_share_step], 5)
      :: ("[nraenv] untyped"%string,
          [optim_step_name untyped_tbool3_dead_right_step
           ; optim_step_name untyped_teither_app_over_either_const_step
           ; optim_step_name groupby_sort_keys_step], 5)
      :: nil.

  Definition run_nraenv_untyped_phase
             {logger:optimizer_logger string nraenv}
             (phaseName:string) (optims:list string) (iterations:nat)
    : nraenv -> nraenv :=
    iter
      (nraenv_map_deep
         (run_optimizer_steps
            phaseName (project_optims nraenv_untyped_optim_list optims)))
      iterations.

  Lemma run_nraenv_untyped_phase_correctness
        {logger:optimizer_logger string nraenv}
        (phaseName:string) (optims:list string) (iterations:nat) (p:nraenv) :
    nraenv_eq p (run_nraenv_untyped_phase phaseName optims iterations p).
  Proof.
    unfold run_nraenv_untyped_phase.
    apply iter_trans; [ typeclasses eauto | intros ].
    apply nraenv_map_deep_untyped_correctness; intros.
    apply run_optimizer_steps_correct.
    apply project_optims_list_correct.
    apply nraenv_untyped_optim_list_correct.
  Qed.

  Definition nraenv_untyped_optim_top
             {logger:optimizer_logger string nraenv}
             (opc:optim_phases_config)
             (p:nraenv) : nraenv :=
    fold_left
      (fun q '(phaseName, optims, iterations) =>
         run_nraenv_untyped_phase phaseName optims iterations q)
      opc p.

  Theorem nraenv_untyped_optim_top_correctness
          {logger:optimizer_logger string nraenv}
          (opc:optim_phases_config) (p:nraenv) :
    nraenv_eq p (nraenv_untyped_optim_top opc p).
  Proof.
    unfold nraenv_untyped_optim_top.
    revert p.
    induction opc as [ | [[phaseName optims] iterations] opc IH]; simpl; intros p.
    - reflexivity.
    - etransitivity; [ | apply IH].
      apply run_nraenv_untyped_phase_correctness.
  Qed.

  Definition nraenv_untyped_optim_top_default
             {logger:optimizer_logger string nraenv}
    : nraenv -> nraenv :=
    nraenv_untyped_optim_top default_nraenv_untyped_optim_phases.

  Theorem nraenv_untyped_optim_top_default_correctness
          {logger:optimizer_logger string nraenv} (p:nraenv) :
    nraenv_eq p (nraenv_untyped_optim_top_default p).
  Proof.
    apply nraenv_untyped_optim_top_correctness.
  Qed.

  (* The whole phase sorts the keys, including below other operators *)
  Example nraenv_untyped_optim_top_default_ex :
    @nraenv_untyped_optim_top_default (silent_optimizer_logger string nraenv)
      (NRAEnvMap NRAEnvID
                 (NRAEnvGroupBy "g" ["b"; "a"]%string NRAEnvID))
    = NRAEnvMap NRAEnvID
                (NRAEnvGroupBy "g" ["a"; "b"]%string NRAEnvID).
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  (** * Examples *)

  Local Definition untyped_optim (p:nraenv) : nraenv :=
    @nraenv_untyped_optim_top_default (silent_optimizer_logger string nraenv) p.

  (* A field of a constant: it ignores ID and is not a field of Env *)
  Local Definition ex_read (t a:string) : nraenv :=
    NRAEnvUnop (OpDot a) (NRAEnvGetConstant t).

  (* The template of a nullable binary operation evaluates its operands once *)
  Example untyped_tnull_binop_share_ex :
    let n1 := ex_read "t" "a" in
    let n2 := ex_read "u" "b" in
    let b := OpNatBinary NatPlus in
    untyped_optim
      (null_app
         (null_app
            (null_app
               (NRAEnvUnop OpLeft (NRAEnvBinop b NRAEnvID (null_app NRAEnvID n2)))
               n1)
            n2)
         n1)
    = tnull_binop_share_target b n1 n2.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  (* The template of SQL's AND: the share phase moves the operands to the
     environment, then the second phase removes the dead branch *)
  Example untyped_tbool3_share_ex :
    let n1 := ex_read "t" "a" in
    let n2 := ex_read "u" "b" in
    let s1 := NRAEnvUnop (OpDot "s1#") NRAEnvEnv in
    let s2 := NRAEnvUnop (OpDot "s2#") NRAEnvEnv in
    untyped_optim
      (nraenv_bool3_template OpAnd NRAEnvID NRAEnvID NRAEnvID
                             NRAEnvID NRAEnvID NRAEnvID NRAEnvID n1 n2)
    = NRAEnvAppEnv
        (nraenv_bool3_template_dead OpAnd NRAEnvID NRAEnvID NRAEnvID
                                    NRAEnvID NRAEnvID NRAEnvID NRAEnvID s1 s2
                                    (NRAEnvConst (dbool false)))
        (NRAEnvBinop OpRecConcat
                     (NRAEnvUnop (OpRec "s1#") n1)
                     (NRAEnvUnop (OpRec "s2#") n2)).
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  (* Operands that are already fields of Env are not shared again, and only the
     dead branch is removed *)
  Example untyped_tbool3_dead_right_ex :
    let s1 := NRAEnvUnop (OpDot "s1#") NRAEnvEnv in
    let s2 := NRAEnvUnop (OpDot "s2#") NRAEnvEnv in
    untyped_optim
      (nraenv_bool3_template OpOr NRAEnvID NRAEnvID NRAEnvID
                             NRAEnvID NRAEnvID NRAEnvID NRAEnvID s1 s2)
    = nraenv_bool3_template_dead OpOr NRAEnvID NRAEnvID NRAEnvID
                                 NRAEnvID NRAEnvID NRAEnvID NRAEnvID s1 s2
                                 (NRAEnvConst (dbool false)).
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  Example untyped_teither_app_over_either_const_ex :
    let a := NRAEnvConst (dbool true) in
    let b := NRAEnvID in
    let x := ex_read "t" "a" in
    untyped_optim
      (NRAEnvApp
         (NRAEnvEither a b)
         (NRAEnvApp (NRAEnvEither NRAEnvID (NRAEnvConst (dleft dunit))) x))
    = NRAEnvApp (NRAEnvEither (NRAEnvEither a b) a) x.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  (* A branch that reads its input is not copied *)
  Example untyped_teither_app_over_either_const_unchanged_ex :
    let p :=
        NRAEnvApp
          (NRAEnvEither NRAEnvID NRAEnvID)
          (NRAEnvApp (NRAEnvEither NRAEnvID (NRAEnvConst (dleft dunit)))
                     (ex_read "t" "a"))
    in
    untyped_optim p = p.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

  (* A plan with no template, whose keys are sorted, is unchanged *)
  Example untyped_unchanged_ex :
    let p :=
        NRAEnvMap
          (null_app (NRAEnvUnop OpLeft NRAEnvID) (ex_read "t" "a"))
          (NRAEnvGroupBy "g" ["a"; "b"]%string (NRAEnvGetConstant "u"))
    in
    untyped_optim p = p.
  Proof.
    vm_compute.
    reflexivity.
  Qed.

End NRAEnvUntypedOptimizer.
