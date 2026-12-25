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
    tests, other tests and other flattened loops. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.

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

    (** [p] holds for some element [m] of [s]. This is not written with a
        flattened loop, which the rewrite would guard again. *)
    Definition pretest_exists (m:var) (s p:nnrc) : nnrc :=
      NNRCBinop OpContains (NNRCConst (dbool true)) (NNRCFor m s p).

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
        else None
      | NNRCUnop OpFlatten (NNRCFor m s b1) =>
        if pretest_indep dep s
        then lift (pretest_exists m s)
                  (pretest_walk (remove string_dec m dep) b1)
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

    (** The step guards the loops that are immediate sub-expressions of [e],
        except when [e] is already the guard of its own loop: applied again, it
        changes nothing. *)
    Definition tfor_pretest_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCIf c e1 e2 =>
        if nnrc_eqdec (pretest_guard e1) e then e
        else NNRCIf (pretest_guard c) (pretest_guard e1) (pretest_guard e2)
      | NNRCUnop u e1 => NNRCUnop u (pretest_guard e1)
      | NNRCBinop b e1 e2 => NNRCBinop b (pretest_guard e1) (pretest_guard e2)
      | NNRCLet x e1 e2 => NNRCLet x (pretest_guard e1) (pretest_guard e2)
      | NNRCFor x e1 e2 => NNRCFor x (pretest_guard e1) (pretest_guard e2)
      | NNRCEither e0 xl e1 xr e2 =>
        NNRCEither (pretest_guard e0) xl (pretest_guard e1) xr (pretest_guard e2)
      | NNRCGroupBy g sl e1 => NNRCGroupBy g sl (pretest_guard e1)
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
    Local Notation name_is x s :=
      (NNRCBinop OpEqual (dot "name" (V x)) (NNRCConst (dstring s))).

    (* TPC-H q07 in small: the nations [n] depend on nothing, the [m] on [x] *)
    Definition pretest_ex_q07_body : nnrc :=
      flatten_for "n" (C "N")
        (flatten_for "m" (dot "ms" (V "x"))
           (NNRCIf (NNRCBinop OpOr
                      (NNRCBinop OpAnd (name_is "n" "A") (name_is "m" "B"))
                      (NNRCBinop OpAnd (name_is "n" "B") (name_is "m" "A")))
                   (bag (V "x")) empty)).

    Definition pretest_ex_q07 : nnrc :=
      flatten_for "x" (C "T") pretest_ex_q07_body.

    Definition pretest_ex_q07_guard : nnrc :=
      NNRCIf (pretest_exists "n" (C "N")
                (NNRCBinop OpOr (name_is "n" "A") (name_is "n" "B")))
             pretest_ex_q07 empty.

    Example pretest_q07 :
      pretest_guard pretest_ex_q07 = pretest_ex_q07_guard.
    Proof. reflexivity. Qed.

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

    (* the step guards the loop from its parent *)
    Example pretest_under_let :
      tfor_pretest_fun (NNRCLet "r" pretest_ex_q07 (V "r"))
      = NNRCLet "r" pretest_ex_q07_guard (V "r").
    Proof. reflexivity. Qed.

    Example pretest_under_let_twice :
      tfor_pretest_fun (tfor_pretest_fun (NNRCLet "r" pretest_ex_q07 (V "r")))
      = tfor_pretest_fun (NNRCLet "r" pretest_ex_q07 (V "r")).
    Proof. reflexivity. Qed.

    Example pretest_guard_node :
      tfor_pretest_fun pretest_ex_q07_guard = pretest_ex_q07_guard.
    Proof. reflexivity. Qed.

    (* A test that depends on neither loop variable: once the inner loop and
       the outer loop are guarded, no sub-expression is changed any more,
       the existence test included. *)
    Definition pretest_ex_nested : nnrc :=
      flatten_for "x" (C "T")
        (NNRCIf (C "k")
                (flatten_for "n" (C "N") (NNRCIf (C "k") (bag (V "x")) empty))
                empty).

    Definition pretest_ex_nested_test : nnrc :=
      NNRCIf (C "k") (pretest_exists "n" (C "N") (C "k"))
             (NNRCConst (dbool false)).

    Example pretest_nested :
      pretest_guard pretest_ex_nested
      = NNRCIf pretest_ex_nested_test pretest_ex_nested empty.
    Proof. reflexivity. Qed.

    Example pretest_nested_stable :
      nnrc_pretest_cost
        (NNRCLet "r" (pretest_guard pretest_ex_nested) (V "r"))
      = 0.
    Proof. reflexivity. Qed.

  End examples.

End NNRCPretest.
