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

(* "for/lookup key": in the body of a loop over a lookup, the field looked up
   is the value looked up.

   BagLookup[f](s, v) is the bag of the records of s whose field f equals v.
   So in { b | x ∈ BagLookup[f](s, v) }, x.f is v. Replacing x.f by v removes
   the null tests that b makes again on x.f, and makes what follows depend on
   the outer value instead of the element. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import NNRCRewriteUtil.
Require Import NNRCRewrite.
Require Import cNNRCVars.

Import ListNotations.

Section NNRCLookupKey.
  Local Open Scope nnrc_scope.
  Context {fruntime:foreign_runtime}.

  (** A value that costs nothing to copy. *)
  Definition lookup_key_cheap (v:nnrc) : bool :=
    match v with
    | NNRCVar _ | NNRCConst _ => true
    | NNRCUnop OpLeft (NNRCVar _) | NNRCUnop OpLeft (NNRCConst _) => true
    | _ => false
    end.

  (** The fields known in the elements of a chain of lookups, with their
      values: those that are cheap and do not mention [x]. *)
  Fixpoint lookup_key_fields (x:var) (s:nnrc) : list (string * nnrc) :=
    match s with
    | NNRCBinop (OpBagLookup f) s1 v =>
      if lookup_key_cheap v
         && (if in_dec string_dec x (nnrc_free_vars v) then false else true)
      then (f, v) :: lookup_key_fields x s1
      else lookup_key_fields x s1
    | _ => nil
    end.

  (** [either (left k) (xl → b1) (xr → b2)] is [let xl = k in b1], everywhere. *)
  Fixpoint either_left_known (e:nnrc) : nnrc :=
    match e with
    | NNRCGetConstant _ => e
    | NNRCVar _ => e
    | NNRCConst _ => e
    | NNRCBinop b e1 e2 =>
      NNRCBinop b (either_left_known e1) (either_left_known e2)
    | NNRCUnop u e1 => NNRCUnop u (either_left_known e1)
    | NNRCLet x e1 e2 =>
      NNRCLet x (either_left_known e1) (either_left_known e2)
    | NNRCFor x e1 e2 =>
      NNRCFor x (either_left_known e1) (either_left_known e2)
    | NNRCIf e1 e2 e3 =>
      NNRCIf (either_left_known e1) (either_left_known e2) (either_left_known e3)
    | NNRCEither ed xl el xr er =>
      match ed with
      | NNRCUnop OpLeft k =>
        NNRCLet xl (either_left_known k) (either_left_known el)
      | _ =>
        NNRCEither (either_left_known ed)
                   xl (either_left_known el) xr (either_left_known er)
      end
    | NNRCGroupBy g sl e1 => NNRCGroupBy g sl (either_left_known e1)
    end.

  (** Replace [x.f] by [v] in [b], stopping under the binders of [x] and of the
      free variables of [v]. *)
  Definition lookup_key_replace (x:var) (b:nnrc) (fv:string * nnrc) : nnrc :=
    nnrc_replace (NNRCUnop (OpDot (fst fv)) (NNRCVar x)) (snd fv)
                 (x :: nnrc_free_vars (snd fv)) b.

  Definition tfor_lookup_key_fun (e:nnrc) : nnrc :=
    match e with
    | NNRCFor x s b =>
      let b' := fold_left (lookup_key_replace x) (lookup_key_fields x s) b in
      if nnrc_eqdec b' b then e else NNRCFor x s (either_left_known b')
    | _ => e
    end.

  (** ** Examples, by computation *)

  Section Examples.
    Local Open Scope string_scope.

    Let x := NNRCVar "x".
    Let y := NNRCVar "y".
    Let z := NNRCVar "z".
    Let w := NNRCVar "w".
    Let t := NNRCGetConstant "T".
    Let empty := NNRCConst (dcoll nil).
    Let dot (a:string) (e:nnrc) := NNRCUnop (OpDot a) e.
    Let left (e:nnrc) := NNRCUnop OpLeft e.
    Let bag (e:nnrc) := NNRCUnop OpBag e.
    Let lookup (a:string) (s v:nnrc) := NNRCBinop (OpBagLookup a) s v.
    Let eq (e1 e2:nnrc) := NNRCBinop OpEqual e1 e2.

    (* The null test on the field looked up becomes a let. *)
    Example tfor_lookup_key_example_either :
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t (left y))
                 (NNRCEither (dot "a" x) "k" (bag (NNRCVar "k")) "r" empty))
      = NNRCFor "x" (lookup "a" t (left y))
                (NNRCLet "k" y (bag (NNRCVar "k"))).
    Proof. vm_compute. reflexivity. Qed.

    (* Both fields of a chain of lookups are known. *)
    Example tfor_lookup_key_example_chain :
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" (lookup "b" t (left z)) (left y))
                 (bag (eq (dot "a" x) (dot "b" x))))
      = NNRCFor "x" (lookup "a" (lookup "b" t (left z)) (left y))
                (bag (eq (left y) (left z))).
    Proof. vm_compute. reflexivity. Qed.

    (* The value looked up mentions the loop variable. *)
    Example tfor_lookup_key_example_mentions_x :
      let e := NNRCFor "x" (lookup "a" t (left x)) (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* The value looked up is not cheap: a field, a computation. *)
    Example tfor_lookup_key_example_not_cheap_dot :
      let e := NNRCFor "x" (lookup "a" t (dot "c" y)) (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    Example tfor_lookup_key_example_not_cheap_plus :
      let v := NNRCBinop (OpNatBinary NatPlus) y (NNRCConst (dnat 1%Z)) in
      let e := NNRCFor "x" (lookup "a" t v) (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* Under an inner loop on x, x.a is another field. *)
    Example tfor_lookup_key_example_rebound_x :
      let inner := NNRCFor "x" t (bag (dot "a" x)) in
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t y)
                 (NNRCBinop OpBagUnion (bag (dot "a" x)) inner))
      = NNRCFor "x" (lookup "a" t y)
                (NNRCBinop OpBagUnion (bag y) inner).
    Proof. vm_compute. reflexivity. Qed.

    (* Under a binder of y, y is another variable. *)
    Example tfor_lookup_key_example_rebound_y :
      let inner := NNRCFor "y" t (bag (eq (dot "a" x) y)) in
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t y)
                 (NNRCBinop OpBagUnion (bag (dot "a" x)) inner))
      = NNRCFor "x" (lookup "a" t y)
                (NNRCBinop OpBagUnion (bag y) inner).
    Proof. vm_compute. reflexivity. Qed.

    (* A record field that only copies the key is left alone. *)
    Example tfor_lookup_key_example_rec_copy :
      let e := NNRCFor "x" (lookup "a" t (left y))
                       (bag (NNRCUnop (OpRec "a") (dot "a" x))) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* An operand of a comparison is replaced. *)
    Example tfor_lookup_key_example_equal :
      tfor_lookup_key_fun
        (NNRCFor "x" (lookup "a" t (left y)) (bag (eq (dot "a" x) w)))
      = NNRCFor "x" (lookup "a" t (left y)) (bag (eq (left y) w)).
    Proof. vm_compute. reflexivity. Qed.

    (* The collection is not a lookup. *)
    Example tfor_lookup_key_example_no_lookup :
      let e := NNRCFor "x" t (bag (dot "a" x)) in
      tfor_lookup_key_fun e = e.
    Proof. vm_compute. reflexivity. Qed.

    (* A second application changes nothing. *)
    Example tfor_lookup_key_example_twice :
      let e := NNRCFor "x" (lookup "a" t (left y))
                       (NNRCEither (dot "a" x) "k" (bag (NNRCVar "k")) "r" empty) in
      tfor_lookup_key_fun (tfor_lookup_key_fun e) = tfor_lookup_key_fun e.
    Proof. vm_compute. reflexivity. Qed.

  End Examples.

End NNRCLookupKey.
