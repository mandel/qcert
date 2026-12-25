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
