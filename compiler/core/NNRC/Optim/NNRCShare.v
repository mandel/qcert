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

(** An expression that contains a loop and occurs twice is computed once:

    e   ~>   let s := E in e[s / E]

    NNRC typing is not unique (the empty bag has many types), so two
    occurrences of [E] may be typed at two different types in [e], and no type
    of [s] fits both. Only "rigid" expressions, whose type is determined by the
    types of their free variables, are shared. *)

Require Import String.
Require Import List.
Require Import Bool.
Require Import Arith.
Require Import ZArith.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import cNNRCShadow.
Require Import TNNRCEq.
Require Import NNRCRewriteUtil.

Section NNRCShare.

  (** ** Rigid expressions *)
  Section rigid.
    Context {fruntime:foreign_runtime}.

    (** The type of the result does not depend on the operand. *)
    Definition nnrc_share_fixed_unop (u:unary_op) : bool :=
      match u with
      | OpNeg | OpToString | OpToText | OpLength | OpSubstring _ _ | OpLike _
      | OpBrand _ | OpCast _ | OpCount | OpNatUnary _ | OpNatSum | OpNatMin
      | OpNatMax | OpNatMean | OpFloatOfNat | OpFloatUnary _ | OpFloatTruncate
      | OpFloatSum | OpFloatMean | OpFloatBagMin | OpFloatBagMax => true
      | _ => false
      end.

    (** The type of the result is determined by the type of the operand. *)
    Definition nnrc_share_det_unop (u:unary_op) : bool :=
      match u with
      | OpIdentity | OpRec _ | OpDot _ | OpRecRemove _ | OpRecProject _ | OpBag
      | OpSingleton | OpFlatten | OpDistinct | OpOrderBy _ | OpUnbrand => true
      | _ => false
      end.

    Definition nnrc_share_fixed_binop (b:binary_op) : bool :=
      match b with
      | OpEqual | OpAnd | OpOr | OpLt | OpLe | OpContains | OpStringConcat
      | OpStringJoin | OpNatBinary _ | OpFloatBinary _ | OpFloatCompare _ => true
      | _ => false
      end.

    (** The type of the result is determined by the type of the first operand. *)
    Definition nnrc_share_det_left_binop (b:binary_op) : bool :=
      match b with
      | OpBagUnion | OpBagDiff | OpBagMin | OpBagMax | OpBagNth | OpBagLookup _ => true
      | _ => false
      end.

    (** The type of the result is determined by the types of both operands. *)
    Definition nnrc_share_det_both_binop (b:binary_op) : bool :=
      match b with
      | OpRecConcat | OpRecMerge => true
      | _ => false
      end.

    (** On core expressions; a group by is expanded first. *)
    Fixpoint nnrc_share_core_rigid (e:nnrc) : bool :=
      match e with
      | NNRCGetConstant _ | NNRCVar _ => true
      | NNRCConst _ => false
      | NNRCUnop u e1 =>
        nnrc_share_fixed_unop u
        || (nnrc_share_det_unop u && nnrc_share_core_rigid e1)
      | NNRCBinop b e1 e2 =>
        nnrc_share_fixed_binop b
        || (nnrc_share_det_left_binop b && nnrc_share_core_rigid e1)
        || (nnrc_share_det_both_binop b
            && nnrc_share_core_rigid e1 && nnrc_share_core_rigid e2)
      | NNRCLet _ e1 e2 | NNRCFor _ e1 e2 =>
        nnrc_share_core_rigid e1 && nnrc_share_core_rigid e2
      | NNRCIf _ e2 e3 => nnrc_share_core_rigid e2 || nnrc_share_core_rigid e3
      | NNRCEither e0 _ e1 _ e2 =>
        nnrc_share_core_rigid e0
        && (nnrc_share_core_rigid e1 || nnrc_share_core_rigid e2)
      | NNRCGroupBy _ _ _ => false
      end.

    Definition nnrc_share_rigid (e:nnrc) : bool :=
      nnrc_share_core_rigid (nnrc_to_nnrc_base e).
  End rigid.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Definition nnrc_share_mem (x:var) (l:list var) : bool :=
      if in_dec string_dec x l then true else false.

    (** The number of occurrences of [E] in [e] that are not under a binder of
        a free variable of [E]. The operand of a group by is not entered. *)
    Fixpoint nnrc_share_count (E e:nnrc) : nat :=
      if e == E then 1
      else
        match e with
        | NNRCUnop _ e1 => nnrc_share_count E e1
        | NNRCBinop _ e1 e2 => nnrc_share_count E e1 + nnrc_share_count E e2
        | NNRCLet x e1 e2 | NNRCFor x e1 e2 =>
          nnrc_share_count E e1
          + (if nnrc_share_mem x (nnrc_free_vars E) then 0 else nnrc_share_count E e2)
        | NNRCIf e1 e2 e3 =>
          nnrc_share_count E e1 + nnrc_share_count E e2 + nnrc_share_count E e3
        | NNRCEither e0 x1 e1 x2 e2 =>
          nnrc_share_count E e0
          + (if nnrc_share_mem x1 (nnrc_free_vars E) then 0 else nnrc_share_count E e1)
          + (if nnrc_share_mem x2 (nnrc_free_vars E) then 0 else nnrc_share_count E e2)
        | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ | NNRCGroupBy _ _ _ => 0
        end.

    (** The same occurrences are replaced by the variable [s]. *)
    Fixpoint nnrc_share_replace (s:var) (E e:nnrc) : nnrc :=
      if e == E then NNRCVar s
      else
        match e with
        | NNRCUnop u e1 => NNRCUnop u (nnrc_share_replace s E e1)
        | NNRCBinop b e1 e2 =>
          NNRCBinop b (nnrc_share_replace s E e1) (nnrc_share_replace s E e2)
        | NNRCLet x e1 e2 =>
          NNRCLet x (nnrc_share_replace s E e1)
                  (if nnrc_share_mem x (nnrc_free_vars E) then e2
                   else nnrc_share_replace s E e2)
        | NNRCFor x e1 e2 =>
          NNRCFor x (nnrc_share_replace s E e1)
                  (if nnrc_share_mem x (nnrc_free_vars E) then e2
                   else nnrc_share_replace s E e2)
        | NNRCIf e1 e2 e3 =>
          NNRCIf (nnrc_share_replace s E e1) (nnrc_share_replace s E e2)
                 (nnrc_share_replace s E e3)
        | NNRCEither e0 x1 e1 x2 e2 =>
          NNRCEither (nnrc_share_replace s E e0)
                     x1 (if nnrc_share_mem x1 (nnrc_free_vars E) then e1
                         else nnrc_share_replace s E e1)
                     x2 (if nnrc_share_mem x2 (nnrc_free_vars E) then e2
                         else nnrc_share_replace s E e2)
        | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ | NNRCGroupBy _ _ _ => e
        end.

    (** A loop, possibly under unary operators. *)
    Fixpoint nnrc_share_loopish (e:nnrc) : bool :=
      match e with
      | NNRCFor _ _ _ | NNRCGroupBy _ _ _ => true
      | NNRCUnop _ e1 => nnrc_share_loopish e1
      | _ => false
      end.

    (** The sub-expressions that contain a loop, use no variable of [bound],
        and are in a position that is always evaluated; the outermost first. *)
    Fixpoint nnrc_share_candidates (bound:list var) (e:nnrc) : list nnrc :=
      (if nnrc_share_loopish e
          && forallb (fun x => negb (nnrc_share_mem x bound)) (nnrc_free_vars e)
       then e :: nil else nil)
      ++ match e with
         | NNRCUnop _ e1 => nnrc_share_candidates bound e1
         | NNRCBinop _ e1 e2 =>
           nnrc_share_candidates bound e1 ++ nnrc_share_candidates bound e2
         | NNRCLet x e1 e2 =>
           nnrc_share_candidates bound e1 ++ nnrc_share_candidates (x::bound) e2
         | NNRCFor _ e1 _ => nnrc_share_candidates bound e1
         | NNRCIf e1 _ _ => nnrc_share_candidates bound e1
         | NNRCEither e0 _ _ _ _ => nnrc_share_candidates bound e0
         | _ => nil
         end.

    Definition tshare_loop_fun (e:nnrc) : nnrc :=
      match find (fun c => nnrc_share_rigid c && Nat.leb 2 (nnrc_share_count c e))
                 (nnrc_share_candidates nil e) with
      | Some E =>
        let s := really_fresh_in nnrc_unshadow_sep "tshare$" nil e in
        NNRCLet s E (nnrc_share_replace s E e)
      | None => e
      end.
  End rewrite.

  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Let dot (a x:string) : nnrc := NNRCUnop (OpDot a) (NNRCVar x).
    Let row : nnrc :=
      NNRCBinop OpRecConcat (NNRCUnop (OpRec "a") (dot "a" "x"))
                (NNRCUnop (OpRec "b") (dot "b" "x")).
    (* group by a over (for x in T do [a: x.a, b: x.b]) *)
    Let G : nnrc :=
      NNRCGroupBy "partition" ("a"::nil) (NNRCFor "x" (NNRCGetConstant "T") row).
    Let s : nnrc := NNRCVar "tshare$".
    Let body (a b:var) : nnrc := NNRCBinop OpBagUnion (NNRCVar a) (NNRCVar b).

    Example tshare_loop_fun_groupby :
      tshare_loop_fun (NNRCLet "a" G (NNRCLet "b" G (body "a" "b")))
      = NNRCLet "tshare$" G (NNRCLet "a" s (NNRCLet "b" s (body "a" "b"))).
    Proof. vm_compute; reflexivity. Qed.

    (* flatten (for g in G do if g.a = 1 then {g.a} else {}) *)
    Let F (g:nnrc) : nnrc :=
      NNRCUnop OpFlatten
               (NNRCFor "g" g
                        (NNRCIf (NNRCBinop OpEqual (dot "a" "g") (NNRCConst (dnat 1%Z)))
                                (NNRCUnop OpBag (dot "a" "g"))
                                (NNRCConst (dcoll nil)))).
    Let guard (e:nnrc) : nnrc :=
      NNRCUnop OpNeg (NNRCBinop OpLe (NNRCUnop OpCount e) (NNRCConst (dnat 0%Z))).

    Example tshare_loop_fun_guard :
      tshare_loop_fun
        (NNRCIf (guard (F G)) (NNRCLet "t" (F G) (NNRCVar "t")) (NNRCConst (dcoll nil)))
      = NNRCLet "tshare$" (F G)
                (NNRCIf (guard s) (NNRCLet "t" s (NNRCVar "t")) (NNRCConst (dcoll nil))).
    Proof. vm_compute; reflexivity. Qed.

    Let loop : nnrc := NNRCFor "x" (NNRCGetConstant "T") (dot "a" "x").

    (* an occurrence inside of the body of a loop *)
    Example tshare_loop_fun_in_loop :
      tshare_loop_fun
        (NNRCLet "a" loop (NNRCFor "y" (NNRCGetConstant "U")
                                   (NNRCBinop OpContains (NNRCVar "y") loop)))
      = NNRCLet "tshare$" loop
                (NNRCLet "a" s (NNRCFor "y" (NNRCGetConstant "U")
                                        (NNRCBinop OpContains (NNRCVar "y") s))).
    Proof. vm_compute; reflexivity. Qed.

    (* the second occurrence is under a binder of a free variable *)
    Example tshare_loop_fun_captured :
      let l := NNRCFor "x" (NNRCVar "v") (dot "a" "x") in
      let e := NNRCLet "a" l (NNRCFor "v" (NNRCGetConstant "U") l) in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* not rigid: the elements are built from a constant *)
    Example tshare_loop_fun_const :
      let l := NNRCFor "x" (NNRCGetConstant "T") (NNRCConst (dnat 1%Z)) in
      let e := NNRCLet "a" l (NNRCLet "b" l (body "a" "b")) in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* not rigid: a left value *)
    Example tshare_loop_fun_left :
      let l := NNRCFor "x" (NNRCGetConstant "T") (NNRCUnop OpLeft (NNRCVar "x")) in
      let e := NNRCLet "a" l (NNRCLet "b" l (body "a" "b")) in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* a single occurrence *)
    Example tshare_loop_fun_once :
      let e := NNRCLet "a" loop (NNRCVar "a") in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* no occurrence is always evaluated *)
    Example tshare_loop_fun_branches :
      let e := NNRCIf (NNRCVar "c") loop loop in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the outermost duplicated expression is taken *)
    Example tshare_loop_fun_outermost :
      let c := NNRCUnop OpCount loop in
      tshare_loop_fun (NNRCBinop OpEqual c c) = NNRCLet "tshare$" c (NNRCBinop OpEqual s s).
    Proof. vm_compute; reflexivity. Qed.

    Example tshare_loop_fun_idempotent :
      let e := NNRCLet "a" G (NNRCLet "b" G (body "a" "b")) in
      tshare_loop_fun (tshare_loop_fun e) = tshare_loop_fun e.
    Proof. vm_compute; reflexivity. Qed.

    (* a group by of records of field reads over an indexed lookup is rigid *)
    Example nnrc_share_rigid_groupby :
      nnrc_share_rigid
        (NNRCGroupBy "partition" ("a"::nil)
                     (NNRCFor "x" (NNRCBinop (OpBagLookup "k") (NNRCGetConstant "T") (NNRCVar "v"))
                              row))
      = true.
    Proof. vm_compute; reflexivity. Qed.

    Example nnrc_share_rigid_left :
      nnrc_share_rigid (NNRCUnop OpLeft (NNRCVar "x")) = false.
    Proof. reflexivity. Qed.
  End examples.

End NNRCShare.
