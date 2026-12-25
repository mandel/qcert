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

(** The key of a group is read from the group record instead of from its
    first row:

    for t in groupby[g; ks](s) do
      ... either nth(t.g, 0) (left x => x.k) (right r => er) ...
    ~>
    for t in groupby[g; ks](s) do ... t.k ...

    when [k] is one of the keys [ks] and is not the partition field [g].
    A group is never empty, all its rows have the key of the group, and the
    key is also a field of the group record. *)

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

Section NNRCFirstKey.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** The key [k] if [either ed (left xl => el) ...] reads the field [k] on
        the first row of the group [t]. *)
    Definition first_key_match (t:var) (g:string) (ks:list string)
               (ed:nnrc) (xl:var) (el:nnrc) : option string :=
      match ed, el with
      | NNRCBinop OpBagNth (NNRCUnop (OpDot g') (NNRCVar t'))
                  (NNRCConst (dnat Z0)),
        NNRCUnop (OpDot k) (NNRCVar x) =>
        if string_dec t' t then
          if string_dec g' g then
            if string_dec x xl then
              if in_dec string_dec k ks then
                if string_dec k g then None else Some k
              else None
            else None
          else None
        else None
      | _, _ => None
      end.

    (** In the body of a loop on the groups [t] of a grouping by [ks] with
        partition field [g]: the key read on the first row of the group is the
        field of the group. *)
    Fixpoint first_key (t:var) (g:string) (ks:list string) (e:nnrc) : nnrc :=
      match e with
      | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ => e
      | NNRCBinop b e1 e2 =>
        NNRCBinop b (first_key t g ks e1) (first_key t g ks e2)
      | NNRCUnop u e1 => NNRCUnop u (first_key t g ks e1)
      | NNRCLet x e1 e2 =>
        NNRCLet x (first_key t g ks e1)
                (if string_dec x t then e2 else first_key t g ks e2)
      | NNRCFor x e1 e2 =>
        NNRCFor x (first_key t g ks e1)
                (if string_dec x t then e2 else first_key t g ks e2)
      | NNRCIf e1 e2 e3 =>
        NNRCIf (first_key t g ks e1) (first_key t g ks e2) (first_key t g ks e3)
      | NNRCEither ed xl el xr er =>
        match first_key_match t g ks ed xl el with
        | Some k => NNRCUnop (OpDot k) (NNRCVar t)
        | None =>
          NNRCEither (first_key t g ks ed)
                     xl (if string_dec xl t then el else first_key t g ks el)
                     xr (if string_dec xr t then er else first_key t g ks er)
        end
      | NNRCGroupBy g' sl e1 => NNRCGroupBy g' sl (first_key t g ks e1)
      end.

    Definition tgroup_first_key_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCFor t (NNRCGroupBy g ks s) body =>
        NNRCFor t (NNRCGroupBy g ks s) (first_key t g ks body)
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
    Local Notation nth i e := (NNRCBinop OpBagNth e (NNRCConst (dnat i))).
    Local Notation rec1 a e := (NNRCUnop (OpRec a) e).
    Local Notation concat a b := (NNRCBinop OpRecConcat a b).

    (* the loop over the groups of T by the keys [a] and [b] *)
    Definition first_key_ex (body:nnrc) : nnrc :=
      NNRCFor "t" (NNRCGroupBy "g" ("a" :: "b" :: nil) (C "T")) body.

    (* the key [k] read on the first row of the group [t] *)
    Definition first_key_ex_read (i:Z) (t k:string) (er:nnrc) : nnrc :=
      NNRCEither (nth i (dot "g" (V t))) "x" (dot k (V "x")) "r" er.

    Definition first_key_ex_read0 (k:string) : nnrc :=
      first_key_ex_read 0%Z "t" k (dot k (C "default")).

    (* TPC-H q15 in small: two keys, one read under a let, one under a loop *)
    Example first_key_q15 :
      tgroup_first_key_fun
        (first_key_ex
           (NNRCLet "y" (first_key_ex_read0 "a")
                    (concat (rec1 "a" (V "y"))
                            (rec1 "s" (NNRCFor "z" (C "U")
                                               (first_key_ex_read0 "b"))))))
      = first_key_ex
          (NNRCLet "y" (dot "a" (V "t"))
                   (concat (rec1 "a" (V "y"))
                           (rec1 "s" (NNRCFor "z" (C "U") (dot "b" (V "t")))))).
    Proof. reflexivity. Qed.

    Example first_key_not_a_key :
      let e := first_key_ex (first_key_ex_read0 "c") in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    (* the key is the partition field *)
    Example first_key_partition :
      let e := NNRCFor "t" (NNRCGroupBy "g" ("g" :: nil) (C "T"))
                 (first_key_ex_read0 "g") in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    Example first_key_second_row :
      let e := first_key_ex
                 (first_key_ex_read 1%Z "t" "a" (dot "a" (C "default"))) in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    Example first_key_other_variable :
      let e := first_key_ex
                 (first_key_ex_read 0%Z "u" "a" (dot "a" (C "default"))) in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    (* the left branch reads another field than the one tested *)
    Example first_key_other_row :
      let e := first_key_ex
                 (NNRCEither (nth 0%Z (dot "g" (V "t")))
                             "x" (dot "a" (V "w")) "r" (V "r")) in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    (* the left branch returns the row *)
    Example first_key_whole_row :
      let e := first_key_ex
                 (NNRCEither (nth 0%Z (dot "g" (V "t")))
                             "x" (V "x") "r" (V "r")) in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    Example first_key_under_let :
      let e := first_key_ex (NNRCLet "t" (C "c") (first_key_ex_read0 "a")) in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    Example first_key_under_for :
      let e := first_key_ex (NNRCFor "t" (C "c") (first_key_ex_read0 "a")) in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    Example first_key_under_either :
      let e := first_key_ex
                 (NNRCEither (C "c") "t" (first_key_ex_read0 "a")
                             "t" (first_key_ex_read0 "b")) in
      tgroup_first_key_fun e = e.
    Proof. reflexivity. Qed.

    (* evaluation on a small table: both sides give the keys of the groups *)
    Definition first_key_ex_row (a b c:Z) : data :=
      drec (("a", dnat a) :: ("b", dnat b) :: ("c", dnat c) :: nil).

    Definition first_key_ex_table : nnrc :=
      NNRCConst (dcoll (first_key_ex_row 1 10 100
                        :: first_key_ex_row 2 20 200
                        :: first_key_ex_row 1 10 300 :: nil)).

    Definition first_key_ex_eval : nnrc :=
      NNRCFor "t" (NNRCGroupBy "g" ("a" :: "b" :: nil) first_key_ex_table)
              (concat (rec1 "x" (first_key_ex_read 0%Z "t" "a" (NNRCConst dunit)))
                      (rec1 "y" (first_key_ex_read 0%Z "t" "b" (NNRCConst dunit)))).

    Definition first_key_ex_result : data :=
      dcoll (drec (("x", dnat 2) :: ("y", dnat 20) :: nil)
             :: drec (("x", dnat 1) :: ("y", dnat 10) :: nil) :: nil).

    Example first_key_eval_rewritten :
      tgroup_first_key_fun first_key_ex_eval <> first_key_ex_eval.
    Proof. discriminate. Qed.

    Example first_key_eval :
      @nnrc_eval _ nil nil nil first_key_ex_eval = Some first_key_ex_result
      /\ @nnrc_eval _ nil nil nil (tgroup_first_key_fun first_key_ex_eval)
         = Some first_key_ex_result.
    Proof. split; reflexivity. Qed.

  End examples.

End NNRCFirstKey.
