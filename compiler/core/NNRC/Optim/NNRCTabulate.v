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

(** An inner loop whose body computes, with a loop, a value that depends on
    the element only:

    { ... f(y) ... | y in v }

    The values of [f] are computed first, in a table that has one record for
    each element, and the loop is over the table:

    { let y := p.key in ... p.val ... | p in { [val: f(y)] ++ [key: y] | y in v } }

    When this loop is inside of another one, the table does not depend on the
    enclosing loop: it can be computed once, before it. *)

Require Import String.
Require Import List.
Require Import Bool.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import cNNRCShadow.
Require Import NNRCRewriteUtil.

Section NNRCTabulate.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    (** [e] contains a loop; a group by is one. *)
    Fixpoint nnrc_tabulate_has_loop (e:nnrc) : bool :=
      match e with
      | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ => false
      | NNRCBinop _ e1 e2 => nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2
      | NNRCUnop _ e1 => nnrc_tabulate_has_loop e1
      | NNRCLet _ e1 e2 => nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2
      | NNRCFor _ _ _ => true
      | NNRCIf e1 e2 e3 =>
        nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2 || nnrc_tabulate_has_loop e3
      | NNRCEither e1 _ e2 _ e3 =>
        nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2 || nnrc_tabulate_has_loop e3
      | NNRCGroupBy _ _ _ => true
      end.

    (** The record of the table for the element [y]. The fields are in this
        order so that the keys of the JavaScript object are sorted. *)
    Definition nnrc_tabulate_pair (y:var) (f:nnrc) : nnrc :=
      NNRCBinop OpRecConcat (NNRCUnop (OpRec "val") f) (NNRCUnop (OpRec "key") (NNRCVar y)).

    (** The construction of a record: it is never taken whole, its costly part
        is taken instead. *)
    Definition nnrc_tabulate_is_rec (e:nnrc) : bool :=
      match e with
      | NNRCUnop (OpRec _) _ | NNRCBinop OpRecConcat _ _ => true
      | _ => false
      end.

    Definition nnrc_tabulate_mem (x:var) (l:list var) : bool :=
      if in_dec string_dec x l then true else false.

    (** [e] can be computed from the element [y] alone: it contains a loop,
        uses [y], uses only [y] and variables of [allowed], and uses no
        variable of [avoid], the binders crossed on the way to it. *)
    Definition nnrc_tabulate_takeable (y:var) (allowed avoid:list var) (e:nnrc) : bool :=
      nnrc_tabulate_has_loop e
      && nnrc_tabulate_mem y (nnrc_free_vars e)
      && forallb (fun x => nnrc_tabulate_mem x (y::allowed) && negb (nnrc_tabulate_mem x avoid))
                 (nnrc_free_vars e).

    (** [nnrc_tabulate_split y allowed avoid r e = Some (f, e')]: [f] is the
        first takeable sub-expression of [e], except for the constructions of
        records, in a position that is always evaluated, and [e'] is [e] with
        [r] at that place. *)
    Fixpoint nnrc_tabulate_split (y:var) (allowed avoid:list var) (r:nnrc) (e:nnrc)
      : option (nnrc*nnrc) :=
      if nnrc_tabulate_takeable y allowed avoid e && negb (nnrc_tabulate_is_rec e)
      then Some (e, r)
      else
        match e with
        | NNRCUnop u e1 =>
          match nnrc_tabulate_split y allowed avoid r e1 with
          | Some (f, e1') => Some (f, NNRCUnop u e1')
          | None => None
          end
        | NNRCBinop b e1 e2 =>
          match nnrc_tabulate_split y allowed avoid r e1 with
          | Some (f, e1') => Some (f, NNRCBinop b e1' e2)
          | None =>
            match nnrc_tabulate_split y allowed avoid r e2 with
            | Some (f, e2') => Some (f, NNRCBinop b e1 e2')
            | None => None
            end
          end
        | NNRCLet x e1 e2 =>
          match nnrc_tabulate_split y allowed avoid r e1 with
          | Some (f, e1') => Some (f, NNRCLet x e1' e2)
          | None =>
            match nnrc_tabulate_split y allowed (x::avoid) r e2 with
            | Some (f, e2') => Some (f, NNRCLet x e1 e2')
            | None => None
            end
          end
        | _ => None
        end.

    (** The rewrite of an inner loop over a variable of [allowed]. When the
        whole body is takeable the whole loop is already independent of the
        enclosing one, and there is nothing to do; this is the case of the
        table that this rewrite makes. *)
    Definition tfor_tabulate_inner (allowed:list var) (e:nnrc) : nnrc :=
      match e with
      | NNRCFor y (NNRCVar v) body =>
        if nnrc_tabulate_mem v allowed && negb (nnrc_tabulate_takeable y allowed nil body)
        then
          let p := really_fresh_in nnrc_unshadow_sep "ttab$" nil e in
          match nnrc_tabulate_split y allowed nil (NNRCUnop (OpDot "val") (NNRCVar p)) body with
          | Some (f, body') =>
            NNRCFor p (NNRCFor y (NNRCVar v) (nnrc_tabulate_pair y f))
                    (NNRCLet y (NNRCUnop (OpDot "key") (NNRCVar p)) body')
          | None => e
          end
        else e
      | _ => e
      end.
  End rewrite.

  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    (* sum { u.a | u in y.0 } *)
    Let total (y:var) : nnrc :=
      NNRCUnop OpNatSum (NNRCFor "u" (NNRCUnop (OpDot "0") (NNRCVar y))
                                 (NNRCUnop (OpDot "a") (NNRCVar "u"))).
    Let lt (e1 e2:nnrc) : nnrc := NNRCUnop OpLeft (NNRCBinop OpLt e1 e2).
    (* the rest of the body depends on the variable [s] of the enclosing loop *)
    Let rest (a:var) : nnrc := NNRCBinop OpEqual (NNRCVar "s") (NNRCVar a).
    Let loop (body:nnrc) : nnrc := NNRCFor "g" (NNRCVar "t") body.
    Let val : nnrc := NNRCUnop (OpDot "val") (NNRCVar "ttab$").
    Let tabulated (f body:nnrc) : nnrc :=
      NNRCFor "ttab$" (NNRCFor "g" (NNRCVar "t") (nnrc_tabulate_pair "g" f))
              (NNRCLet "g" (NNRCUnop (OpDot "key") (NNRCVar "ttab$")) body).
    Let allowed : list var := "t"::"w"::nil.

    (* the value of a let *)
    Example tfor_tabulate_inner_let :
      tfor_tabulate_inner allowed (loop (NNRCLet "a" (NNRCUnop OpLeft (total "g")) (rest "a")))
      = tabulated (NNRCUnop OpLeft (total "g")) (NNRCLet "a" val (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* a let in the value of a let: here [s] keeps the inner let from being taken whole *)
    Example tfor_tabulate_inner_nested_let :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (NNRCLet "b" (total "g") (rest "b")) (rest "a")))
      = tabulated (total "g") (NNRCLet "a" (NNRCLet "b" val (rest "b")) (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* the operand of an operator: [s] is not allowed *)
    Example tfor_tabulate_inner_operand :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (lt (total "g") (NNRCVar "s")) (rest "a")))
      = tabulated (total "g") (NNRCLet "a" (lt val (NNRCVar "s")) (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* the same with an allowed variable: the comparison is taken too *)
    Example tfor_tabulate_inner_operand_allowed :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (lt (total "g") (NNRCVar "w")) (rest "a")))
      = tabulated (lt (total "g") (NNRCVar "w")) (NNRCLet "a" val (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* the body of a let *)
    Example tfor_tabulate_inner_let_body :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (NNRCVar "s") (NNRCBinop OpEqual (NNRCVar "a") (total "g"))))
      = tabulated (total "g") (NNRCLet "a" (NNRCVar "s") (NNRCBinop OpEqual (NNRCVar "a") val)).
    Proof. vm_compute; reflexivity. Qed.

    (* the sub-expression uses the variable of a let above it, that hides an
       allowed one *)
    Example tfor_tabulate_inner_crossed_binder :
      let e := loop (NNRCLet "w" (NNRCVar "s")
                             (NNRCFor "u" (NNRCUnop (OpDot "0") (NNRCVar "g")) (NNRCVar "w"))) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the sub-expression, a loop, uses a variable that is not allowed *)
    Example tfor_tabulate_inner_not_allowed :
      let e := loop (NNRCLet "a" (NNRCFor "u" (NNRCUnop (OpDot "0") (NNRCVar "g")) (NNRCVar "s"))
                             (rest "a")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the sub-expression does not use the element *)
    Example tfor_tabulate_inner_no_element :
      let e := loop (NNRCLet "a" (total "w") (rest "a")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the whole body is takeable *)
    Example tfor_tabulate_inner_whole_body :
      let e := loop (NNRCLet "a" (total "g") (lt (NNRCVar "a") (NNRCVar "w"))) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* no takeable expression under an if: it is not always evaluated *)
    Example tfor_tabulate_inner_if :
      let e := loop (NNRCIf (rest "g") (total "g") (NNRCVar "s")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* a record is not taken whole, the value of its field is *)
    Example nnrc_tabulate_split_pair :
      nnrc_tabulate_split "g" allowed nil val (nnrc_tabulate_pair "g" (total "g"))
      = Some (total "g", nnrc_tabulate_pair "g" val).
    Proof. vm_compute; reflexivity. Qed.

    (* the loop that makes a table is not rewritten again *)
    Example tfor_tabulate_inner_table :
      let e := loop (nnrc_tabulate_pair "g" (total "g")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.
  End examples.

End NNRCTabulate.
