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
   sorted has no type, so the phase sorts them.

   The existing [run_phases] keeps a rewritten plan only when a cost strictly
   decreases, and sorting keys does not change the size of a plan. This phase
   therefore applies its steps a fixed number of times, with no cost test. *)

Require Import String.
Require Import List.
Require Import Equivalence.
Require Import Morphisms.
Require Import Setoid.
Require Import Utils.
Require Import DataRuntime.
Require Import cNRAEnv.
Require Import cNRAEnvEq.
Require Import NRAEnv.
Require Import NRAEnvEq.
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

  (** * The phase *)

  Definition groupby_sort_keys_step
    := mkOptimizerStep
         "groupby/sort keys" (* name *)
         "Sorts the keys of a GroupBy and removes duplicates" (* description *)
         "groupby_sort_keys_fun" (* lemma name *)
         groupby_sort_keys_fun (* lemma *).

  Definition groupby_sort_keys_step_correct
    := mkOptimizerStepModel groupby_sort_keys_step groupby_sort_keys_fun_correctness.

  Definition nraenv_untyped_optim_list : list (@OptimizerStep nraenv)
    := [ groupby_sort_keys_step ].

  Definition nraenv_untyped_optim_model_list : list (OptimizerStepModel nraenv_eq)
    := [ groupby_sort_keys_step_correct ].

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
     whole plan. The default is one pass: [nraenv_map_deep] applies the step to
     every operator, and sorting keys creates no new GroupBy. *)
  Definition default_nraenv_untyped_optim_phases : optim_phases_config :=
    ("[nraenv] untyped"%string,
     [optim_step_name groupby_sort_keys_step], 1) :: nil.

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

End NRAEnvUntypedOptimizer.
