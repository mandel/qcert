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
        then lift (fun p =>
                     NNRCBinop
                       OpLt (NNRCConst (dnat 0%Z))
                       (NNRCUnop
                          OpCount
                          (NNRCUnop
                             OpFlatten
                             (NNRCFor m s
                                      (NNRCIf p (NNRCUnop OpBag (NNRCConst dunit))
                                              (NNRCConst (dcoll nil)))))))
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
        else b
      | NNRCLet x e b1 =>
        NNRCLet x e (pretest_place (x::scope) (pretest_forget x known) b1)
      | NNRCEither e xl b1 xr b2 =>
        if pretest_empty b2
        then NNRCEither e xl
                        (pretest_place (xl::scope) (pretest_forget xl known) b1)
                        xr b2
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

  End examples.

End NNRCPretest.
