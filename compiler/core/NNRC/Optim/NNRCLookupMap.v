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

(* "lookup/map": a lookup in a map that copies the key from its element is the
   map of a lookup.

   A derived table renames the columns of a table:
     { [a': x.a] ⊕ [b': x.b] | x ∈ s }
   A lookup in it by a' builds the whole renamed copy and then indexes it. The
   same lookup in s by a, renamed afterwards, indexes s itself and builds only
   the records found:
     { [a': x.a] ⊕ [b': x.b] | x ∈ BagLookup[a](s, v) } *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.

Import ListNotations.

Section NNRCLookupMap.
  Local Open Scope nnrc_scope.
  Context {fruntime:foreign_runtime}.

  (** The fields of a record written as a concatenation of one-field records. *)
  Fixpoint rec_chain_fields (r:nnrc) : option (list (string * nnrc)) :=
    match r with
    | NNRCUnop (OpRec f) e => Some ((f, e) :: nil)
    | NNRCBinop OpRecConcat a b =>
      match rec_chain_fields a, rec_chain_fields b with
      | Some fa, Some fb => Some (fa ++ fb)
      | _, _ => None
      end
    | _ => None
    end.

  Definition tlookup_over_map_fun (e:nnrc) : nnrc :=
    match e with
    | NNRCBinop (OpBagLookup k') (NNRCFor x s r) v =>
      match rec_chain_fields r with
      | Some fs =>
        match filter (fun fe => if string_dec (fst fe) k' then true else false) fs with
        | (_, NNRCUnop (OpDot k) (NNRCVar y)) :: nil =>
          if string_dec y x then NNRCFor x (NNRCBinop (OpBagLookup k) s v) r else e
        | _ => e
        end
      | None => e
      end
    | _ => e
    end.

  (** ** Examples, by computation *)

  Section Examples.
    Local Open Scope string_scope.

    Let x := NNRCVar "x".
    Let y := NNRCVar "y".
    Let t := NNRCGetConstant "T".
    Let dot (a:string) (e:nnrc) := NNRCUnop (OpDot a) e.
    Let field (a:string) (e:nnrc) := NNRCUnop (OpRec a) e.
    Let concat (e1 e2:nnrc) := NNRCBinop OpRecConcat e1 e2.
    Let lookup (a:string) (s v:nnrc) := NNRCBinop (OpBagLookup a) s v.
    Let key := NNRCUnop OpLeft y.
    (* lookup_a'({ r | x ∈ T }, left y) *)
    Let over (r:nnrc) := lookup "a'" (NNRCFor "x" t r) key.

    Example tlookup_over_map_example_concat :
      let r := concat (field "a'" (dot "a" x)) (field "b'" (dot "b" x)) in
      tlookup_over_map_fun (over r) = NNRCFor "x" (lookup "a" t key) r.
    Proof. vm_compute. reflexivity. Qed.

    Example tlookup_over_map_example_one_field :
      let r := field "a'" (dot "a" x) in
      tlookup_over_map_fun (over r) = NNRCFor "x" (lookup "a" t key) r.
    Proof. vm_compute. reflexivity. Qed.

    (* The key field is computed. *)
    Example tlookup_over_map_example_computed :
      let e := over (field "a'" (NNRCBinop (OpNatBinary NatPlus) (dot "a" x)
                                           (NNRCConst (dnat 1%Z)))) in
      tlookup_over_map_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* The key field is read from another variable. *)
    Example tlookup_over_map_example_other_var :
      let e := over (field "a'" (dot "a" y)) in
      tlookup_over_map_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* The key field is read through two fields. *)
    Example tlookup_over_map_example_two_fields :
      let e := over (field "a'" (dot "a" (dot "c" x))) in
      tlookup_over_map_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* The key field occurs twice: the second one wins. *)
    Example tlookup_over_map_example_twice_field :
      let e := over (concat (field "a'" (dot "a" x)) (field "a'" (dot "b" x))) in
      tlookup_over_map_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* The body is not a concatenation of one-field records. *)
    Example tlookup_over_map_example_var :
      let e := over x in
      tlookup_over_map_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    Example tlookup_over_map_example_const_record :
      let e := over (concat (field "a'" (dot "a" x))
                            (NNRCConst (drec (("b'", dnat 1%Z) :: nil)))) in
      tlookup_over_map_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* A second application changes nothing. *)
    Example tlookup_over_map_example_twice :
      let e := over (concat (field "a'" (dot "a" x)) (field "b'" (dot "b" x))) in
      tlookup_over_map_fun (tlookup_over_map_fun e) = tlookup_over_map_fun e.
    Proof. vm_compute. reflexivity. Qed.

    (* Both sides evaluate to the same bag, here the renamed copy of the two
       records whose field a is 2. *)
    Let row (a b:Z) := drec (("a", dnat a) :: ("b", dnat b) :: nil).
    Let renamed (a b:Z) := drec (("a'", dnat a) :: ("b'", dnat b) :: nil).
    Let rows := NNRCConst (dcoll (row 1 10 :: row 2 20 :: row 2 30 :: nil)%Z).

    Example tlookup_over_map_example_eval h :
      let r := concat (field "a'" (dot "a" x)) (field "b'" (dot "b" x)) in
      let e := lookup "a'" (NNRCFor "x" rows r) (NNRCConst (dnat 2%Z)) in
      @nnrc_eval _ h nil nil e = Some (dcoll (renamed 2 20 :: renamed 2 30 :: nil)%Z)
      /\ @nnrc_eval _ h nil nil (tlookup_over_map_fun e) = @nnrc_eval _ h nil nil e.
    Proof. vm_compute. split; reflexivity. Qed.

  End Examples.

End NNRCLookupMap.
