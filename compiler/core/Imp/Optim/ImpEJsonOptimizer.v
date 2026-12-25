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

Require Import String.
Require Import List.
Require Import EJsonRuntime.
Require Import Imp.
Require Import ImpEJson.
Require Import ImpEJsonEval.
Require Import ImpEJsonOptimizerEngine.
Require Import ImpEJsonRewrite.

(* XXX This is a temporary place-holder, includes only for loop rewrites *)
Section ImpEJsonOptimizer.
  Context {foreign_ejson_model:Set}.
  Context {fejson:foreign_ejson foreign_ejson_model}.
  Context {foreign_ejson_runtime_op : Set}.
  Context {fejruntime:foreign_ejson_runtime foreign_ejson_runtime_op}.

  (** XXX Empty optimizations for now *)
  Definition nooptims (q:@imp_ejson_stmt foreign_ejson_model foreign_ejson_runtime_op) := q.
  Lemma nooptims_correct h s j:
    imp_ejson_stmt_eval h s j = imp_ejson_stmt_eval h (nooptims s) j.
  Proof.
    reflexivity.
  Qed.

  (* record literals built by concatenation become one object literal *)
  Definition imp_ejson_rec_literal_optim
             (q:@imp_ejson foreign_ejson_model foreign_ejson_runtime_op) : imp_ejson :=
    imp_ejson_block_rewrite
      (imp_ejson_stmt_expr_rewrite (imp_ejson_expr_map_deep imp_ejson_rec_concat_fuse))
      q.

  Lemma imp_ejson_rec_literal_optim_correct h (σ : list (string * ejson)) (q:imp_ejson) :
    imp_ejson_eval_top_on_ejson h σ q =
    imp_ejson_eval_top_on_ejson h σ (imp_ejson_rec_literal_optim q).
  Proof.
    unfold imp_ejson_eval_top_on_ejson, imp_ejson_rec_literal_optim.
    rewrite <- (imp_ejson_block_rewrite_correct
                  (imp_ejson_stmt_expr_rewrite (imp_ejson_expr_map_deep imp_ejson_rec_concat_fuse))).
    - reflexivity.
    - intros s j.
      apply imp_ejson_stmt_expr_rewrite_correct.
      apply imp_ejson_expr_map_deep_correct.
      apply imp_ejson_rec_concat_fuse_correct.
  Qed.

  (* the expression rewrites of the stage, innermost expressions first; at each node the record literal, then the push *)
  Definition imp_ejson_expr_optim
             (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op) : imp_ejson_expr :=
    imp_ejson_expr_map_deep (fun e => imp_ejson_union_push (imp_ejson_rec_concat_fuse e)) e.

  Lemma imp_ejson_expr_optim_correct h (σ:pd_jbindings)
        (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op) :
    imp_ejson_expr_eval h σ e = imp_ejson_expr_eval h σ (imp_ejson_expr_optim e).
  Proof.
    apply imp_ejson_expr_map_deep_correct.
    intros s e0.
    rewrite <- imp_ejson_union_push_correct.
    apply imp_ejson_rec_concat_fuse_correct.
  Qed.

  (* record literals, and union with a one-element array becomes a push *)
  Definition imp_ejson_push_optim
             (q:@imp_ejson foreign_ejson_model foreign_ejson_runtime_op) : imp_ejson :=
    imp_ejson_block_rewrite (imp_ejson_stmt_expr_rewrite imp_ejson_expr_optim) q.

  Lemma imp_ejson_push_optim_correct h (σ : list (string * ejson)) (q:imp_ejson) :
    imp_ejson_eval_top_on_ejson h σ q =
    imp_ejson_eval_top_on_ejson h σ (imp_ejson_push_optim q).
  Proof.
    unfold imp_ejson_eval_top_on_ejson, imp_ejson_push_optim.
    rewrite <- (imp_ejson_block_rewrite_correct
                  (imp_ejson_stmt_expr_rewrite imp_ejson_expr_optim)).
    - reflexivity.
    - intros s j.
      apply imp_ejson_stmt_expr_rewrite_correct.
      apply imp_ejson_expr_optim_correct.
  Qed.

  Section ExamplesExprOptim.
    Import ListNotations.
    Local Open Scope string_scope.

    Local Notation obj atts el := (ImpExprOp (EJsonOpObject atts) el).
    Local Notation v := (ImpExprVar "v").
    Local Notation x := (ImpExprVar "x").
    Local Notation y := (ImpExprVar "y").

    (* the record inside the one-element array is fused first, then the union becomes a push *)
    Example imp_ejson_expr_optim_push_record :
      imp_ejson_expr_optim
        (ImpExprRuntimeCall
           EJsonRuntimeUnion
           [v; ImpExprRuntimeCall
                 EJsonRuntimeArray
                 [ImpExprRuntimeCall EJsonRuntimeRecConcat [obj ["b"] [x]; obj ["a"] [y]]]])
      = ImpExprRuntimeCall EJsonRuntimeArrayPush [v; obj ["a"; "b"] [y; x]].
    Proof. reflexivity. Qed.

  End ExamplesExprOptim.

  Definition imp_ejson_optim_top (q:@imp_ejson foreign_ejson_model foreign_ejson_runtime_op) : imp_ejson :=
    imp_ejson_rec_literal_optim q.

  Section Correctness.
    Lemma imp_ejson_optim_top_correct h (σ : list (string * ejson)) (q:imp_ejson) :
        imp_ejson_eval_top_on_ejson h σ q =
        imp_ejson_eval_top_on_ejson h σ (imp_ejson_optim_top q).
    Proof.
      apply imp_ejson_rec_literal_optim_correct.
    Qed.
      
  End Correctness.
End ImpEJsonOptimizer.
