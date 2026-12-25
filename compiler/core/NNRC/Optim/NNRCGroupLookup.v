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

(** Membership in the keys of a filtered grouping is tested on the group of
    the key, found by a lookup, instead of grouping the whole bag:

    contains([f: v],
             flatten { let t = g.p in
                       if c then {[f: key of the first row of t]} else {}
                     | g in group by k of s })
    ~>  if 0 < count(L) then c[t := L] else false
        where L = BagLookup[k](s, v) *)

Require Import String.
Require Import List.
Require Import Bool.
Require Import BinInt.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.

Section NNRCGroupLookup.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** [g] does not occur in [c], and [c] binds no free variable of [look] *)
    Definition group_lookup_fresh (g:var) (c look:nnrc) : bool :=
      negb (existsb (String.eqb g) (nnrc_free_vars c))
      && forallb (fun x => negb (existsb (String.eqb x) (nnrc_free_vars look)))
                 (nnrc_bound_vars c).

    (** The group is not empty and passes the test. *)
    Definition group_lookup_test (t:var) (c:nnrc) : nnrc :=
      NNRCIf (NNRCBinop OpLt (NNRCConst (dnat 0%Z)) (NNRCUnop OpCount (NNRCVar t)))
             c
             (NNRCConst (dbool false)).

    Definition tcontains_group_lookup_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCBinop
          OpContains
          (NNRCUnop (OpRec f1) v)
          (NNRCUnop
             OpFlatten
             (NNRCFor
                g (NNRCGroupBy p (k::nil) s)
                (NNRCLet
                   t (NNRCUnop (OpDot p') (NNRCVar g'))
                   (NNRCIf
                      c
                      (NNRCUnop
                         OpBag
                         (NNRCUnop
                            (OpRec f2)
                            (NNRCEither
                               (NNRCBinop OpBagNth (NNRCVar t') (NNRCConst (dnat 0%Z)))
                               xl (NNRCUnop (OpDot k') (NNRCVar xl')) _ _)))
                      (NNRCConst (dcoll nil)))))) =>
        let look := NNRCBinop (OpBagLookup k) s v in
        if String.eqb f1 f2 && String.eqb p p' && String.eqb g g'
           && String.eqb t t' && String.eqb xl xl' && String.eqb k k'
           && negb (String.eqb t g) && group_lookup_fresh g c look
        then nnrc_subst (group_lookup_test t c) t look
        else e
      | _ => e
      end.

  End rewrite.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Local Notation V x := (NNRCVar x).
    Local Notation dot a e := (NNRCUnop (OpDot a) e).
    Local Notation nat_ n := (NNRCConst (dnat n%Z)).

    (* [contains([f: v], flatten { let t = g.partition in
                    if c then {[f': first(t).key']} else {} | g in group by ks of s })] *)
    Definition group_lookup_ex (f f' key' : string) (ks:list string) (v c s:nnrc)
      : nnrc :=
      NNRCBinop
        OpContains (NNRCUnop (OpRec f) v)
        (NNRCUnop
           OpFlatten
           (NNRCFor
              "g" (NNRCGroupBy "partition" ks s)
              (NNRCLet
                 "t" (dot "partition" (V "g"))
                 (NNRCIf
                    c
                    (NNRCUnop
                       OpBag
                       (NNRCUnop
                          (OpRec f')
                          (NNRCEither
                             (NNRCBinop OpBagNth (V "t") (nat_ 0))
                             "x" (dot key' (V "x")) "y" (nat_ 0))))
                    (NNRCConst (dcoll nil)))))).

    (* [300 < sum { r.q | r in t }] *)
    Definition group_lookup_ex_test : nnrc :=
      NNRCBinop OpLt (nat_ 300)
                (NNRCUnop OpNatSum (NNRCFor "r" (V "t") (dot "q" (V "r")))).

    (* TPC-H q18 in small *)
    Example group_lookup_q18 :
      tcontains_group_lookup_fun
        (group_lookup_ex "o" "o" "k" ("k"::nil) (dot "o" (V "c"))
                         group_lookup_ex_test (V "lineitem"))
      = NNRCIf
          (NNRCBinop
             OpLt (nat_ 0)
             (NNRCUnop OpCount
                       (NNRCBinop (OpBagLookup "k") (V "lineitem") (dot "o" (V "c")))))
          (NNRCBinop
             OpLt (nat_ 300)
             (NNRCUnop
                OpNatSum
                (NNRCFor "r"
                         (NNRCBinop (OpBagLookup "k") (V "lineitem") (dot "o" (V "c")))
                         (dot "q" (V "r")))))
          (NNRCConst (dbool false)).
    Proof. reflexivity. Qed.

    Example group_lookup_field_names :
      let e := group_lookup_ex "o" "p" "k" ("k"::nil) (V "v")
                               group_lookup_ex_test (V "lineitem") in
      tcontains_group_lookup_fun e = e.
    Proof. reflexivity. Qed.

    Example group_lookup_other_key :
      let e := group_lookup_ex "o" "o" "q" ("k"::nil) (V "v")
                               group_lookup_ex_test (V "lineitem") in
      tcontains_group_lookup_fun e = e.
    Proof. reflexivity. Qed.

    Example group_lookup_two_keys :
      let e := group_lookup_ex "o" "o" "k" ("k"::"q"::nil) (V "v")
                               group_lookup_ex_test (V "lineitem") in
      tcontains_group_lookup_fun e = e.
    Proof. reflexivity. Qed.

    Example group_lookup_test_uses_group :
      let e := group_lookup_ex "o" "o" "k" ("k"::nil) (V "v")
                               (dot "flag" (V "g")) (V "lineitem") in
      tcontains_group_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* the loop variable [r] of the test would capture the [r] of [v] *)
    Example group_lookup_capture :
      let e := group_lookup_ex "o" "o" "k" ("k"::nil) (V "r")
                               group_lookup_ex_test (V "lineitem") in
      tcontains_group_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* both sides on a constant bag: the group of key 1 passes the test, the
       group of key 2 does not, and there is no group of key 3 *)
    Definition group_lookup_ex_rows : nnrc :=
      NNRCConst
        (dcoll
           (drec (("k", dnat 1%Z) :: ("q", dnat 200%Z) :: nil)
            :: drec (("k", dnat 2%Z) :: ("q", dnat 100%Z) :: nil)
            :: drec (("k", dnat 1%Z) :: ("q", dnat 150%Z) :: nil)
            :: nil)).

    Definition group_lookup_ex_key (n:Z) : nnrc :=
      group_lookup_ex "o" "o" "k" ("k"::nil) (NNRCConst (dnat n))
                      group_lookup_ex_test group_lookup_ex_rows.

    Example group_lookup_eval_pass (h:brand_relation_t) :
      @nnrc_eval _ h nil nil (group_lookup_ex_key 1) = Some (dbool true)
      /\ @nnrc_eval _ h nil nil (tcontains_group_lookup_fun (group_lookup_ex_key 1))
         = Some (dbool true).
    Proof. split; reflexivity. Qed.

    Example group_lookup_eval_fail (h:brand_relation_t) :
      @nnrc_eval _ h nil nil (group_lookup_ex_key 2) = Some (dbool false)
      /\ @nnrc_eval _ h nil nil (tcontains_group_lookup_fun (group_lookup_ex_key 2))
         = Some (dbool false).
    Proof. split; reflexivity. Qed.

    Example group_lookup_eval_absent (h:brand_relation_t) :
      @nnrc_eval _ h nil nil (group_lookup_ex_key 3) = Some (dbool false)
      /\ @nnrc_eval _ h nil nil (tcontains_group_lookup_fun (group_lookup_ex_key 3))
         = Some (dbool false).
    Proof. split; reflexivity. Qed.

  End examples.

End NNRCGroupLookup.
