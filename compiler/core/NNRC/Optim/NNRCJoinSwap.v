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

(** The two loops of a join are swapped when its result is only summed or
    counted, so that the loop starts from the filtered table:

    flatten { either x.k1 (h => flatten { e | y in F(lookup[k2](b, left h)) })
                          (r => {}) | x in $a }
    ~>
    flatten { either y.k2 (h => flatten { e | x in lookup[k1]($a, left h) })
                          (r => {}) | y in F(b) }

    where [F] is a sequence of lookups of constants. The rows are the same, in
    another order: the rewrite applies under a grouping without key whose body
    reads the group only as a bag, under a sum of naturals or a count. *)

Require Import String.
Require Import List.
Require Import Bool.
Require Import BinInt.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.

Section NNRCJoinSwap.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** constant lookups put around a collection, innermost first *)
    Definition lookup_wrap (b:nnrc) (ls:list (string * nnrc)) : nnrc :=
      fold_left (fun s kv => NNRCBinop (OpBagLookup (fst kv)) s (snd kv)) ls b.

    (** [s] is constant lookups around the lookup of [Left(h)] by [k2] in [b] *)
    Fixpoint join_chain (h:var) (s:nnrc)
      : option (nnrc * string * list (string * nnrc)) :=
      match s with
      | NNRCBinop (OpBagLookup k) s1 v =>
        if nnrc_eqdec v (NNRCUnop OpLeft (NNRCVar h))
        then (* the keyed lookup must be the innermost one *)
          match s1 with
          | NNRCBinop (OpBagLookup _) _ _ => None
          | _ => Some (s1, k, nil)
          end
        else
          match v with
          | NNRCConst _ | NNRCUnop OpLeft (NNRCConst _) =>
            match join_chain h s1 with
            | Some (b, k2, ls) => Some (b, k2, ls ++ (k, v) :: nil)
            | None => None
            end
          | _ => None
          end
      | _ => None
      end.

    Definition join_swap (j:nnrc) : option nnrc :=
      match j with
      | NNRCUnop
          OpFlatten
          (NNRCFor
             x (NNRCGetConstant a)
             (NNRCEither
                (NNRCUnop (OpDot k1) (NNRCVar x'))
                h (NNRCUnop OpFlatten (NNRCFor y wb e))
                r (NNRCConst (dcoll nil)))) =>
        match join_chain h wb with
        | Some (b, k2, ls) =>
          if String.eqb x' x
             && match ls with nil => false | _ => true end
             && negb (String.eqb x h) && negb (String.eqb x y)
             && negb (String.eqb h y)
             && negb (existsb (String.eqb x) (nnrc_free_vars b))
             && negb (existsb (String.eqb h) (nnrc_free_vars b))
          then
            Some
              (NNRCUnop
                 OpFlatten
                 (NNRCFor
                    y (lookup_wrap b ls)
                    (NNRCEither
                       (NNRCUnop (OpDot k2) (NNRCVar y))
                       h (NNRCUnop
                            OpFlatten
                            (NNRCFor
                               x (NNRCBinop (OpBagLookup k1)
                                            (NNRCGetConstant a)
                                            (NNRCUnop OpLeft (NNRCVar h)))
                               e))
                       r (NNRCConst (dcoll nil)))))
          else None
        | None => None
        end
      | _ => None
      end.

    (** [e] is the bag [t.g] *)
    Definition is_group (t:var) (g:string) (e:nnrc) : bool :=
      match e with
      | NNRCUnop (OpDot g') (NNRCVar x) => String.eqb g' g && String.eqb x t
      | _ => false
      end.

    (** the body [f] of a loop on [r] does not read [t] *)
    Definition loop_ignores (t r:var) (f:nnrc) : bool :=
      String.eqb r t || negb (existsb (String.eqb t) (nnrc_free_vars f)).

    (** [u(e)] is an aggregate of the bag [t.g] that ignores its order *)
    Definition group_agg (t:var) (g:string) (u:unary_op) (e:nnrc) : bool :=
      match u with
      | OpCount => is_group t g e
      | OpNatSum =>
        match e with
        | NNRCUnop OpFlatten (NNRCFor r s f) => is_group t g s && loop_ignores t r f
        | NNRCFor r s f => is_group t g s && loop_ignores t r f
        | _ => false
        end
      | _ => false
      end.

    (** [e] reads [t] only as the bag [t.g] under a sum of naturals or a
        count *)
    Fixpoint perm_use (t:var) (g:string) (e:nnrc) : bool :=
      match e with
      | NNRCGetConstant _ => true
      | NNRCVar x => negb (String.eqb x t)
      | NNRCConst _ => true
      | NNRCBinop _ e1 e2 => perm_use t g e1 && perm_use t g e2
      | NNRCUnop u e1 => group_agg t g u e1 || perm_use t g e1
      | NNRCLet x e1 e2 =>
        perm_use t g e1 && (String.eqb x t || perm_use t g e2)
      | NNRCFor x e1 e2 =>
        perm_use t g e1 && (String.eqb x t || perm_use t g e2)
      | NNRCIf e1 e2 e3 =>
        perm_use t g e1 && perm_use t g e2 && perm_use t g e3
      | NNRCEither ed xl el xr er =>
        perm_use t g ed
        && (String.eqb xl t || perm_use t g el)
        && (String.eqb xr t || perm_use t g er)
      | NNRCGroupBy _ _ e1 => perm_use t g e1
      end.

    Definition tgroup_join_swap_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCFor t (NNRCGroupBy g nil j) body =>
        match join_swap j with
        | Some j' =>
          if perm_use t g body then NNRCFor t (NNRCGroupBy g nil j') body else e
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
    Local Notation T x := (NNRCGetConstant x).
    Local Notation dot a e := (NNRCUnop (OpDot a) e).
    Local Notation str s := (NNRCConst (dstring s)).
    Local Notation lookup_ k s v := (NNRCBinop (OpBagLookup k) s v).
    Local Notation left_ e := (NNRCUnop OpLeft e).
    Local Notation flatten e := (NNRCUnop OpFlatten e).
    Local Notation empty := (NNRCConst (dcoll nil)).

    (* [flatten { either x.partkey (h => flatten { e | y in wb }) (r => {})
                | x in outer }] *)
    Definition join_swap_ex (x y:var) (outer wb:nnrc) : nnrc :=
      flatten
        (NNRCFor
           x outer
           (NNRCEither
              (dot "partkey" (V x))
              "h" (flatten
                     (NNRCFor
                        y wb
                        (NNRCUnop
                           OpBag (NNRCUnop (OpRec "price") (dot "price" (V x))))))
              "r" empty)).

    (* the lines of the parts of one brand, by part *)
    Definition join_swap_ex_wb : nnrc :=
      lookup_ "brand" (lookup_ "partkey" (T "part") (left_ (V "h")))
              (left_ (str "B23")).

    Definition join_swap_ex_join : nnrc :=
      join_swap_ex "x" "y" (T "lineitem") join_swap_ex_wb.

    Definition join_swap_ex_swapped : nnrc :=
      flatten
        (NNRCFor
           "y" (lookup_ "brand" (T "part") (left_ (str "B23")))
           (NNRCEither
              (dot "partkey" (V "y"))
              "h" (flatten
                     (NNRCFor
                        "x" (lookup_ "partkey" (T "lineitem") (left_ (V "h")))
                        (NNRCUnop
                           OpBag (NNRCUnop (OpRec "price") (dot "price" (V "x"))))))
              "r" empty)).

    (* [sum { r.price | r in t.g }] *)
    Definition join_swap_ex_sum : nnrc :=
      NNRCUnop
        OpNatSum
        (flatten
           (NNRCFor "r" (dot "g" (V "t")) (NNRCUnop OpBag (dot "price" (V "r"))))).

    Definition join_swap_ex_query (j body:nnrc) : nnrc :=
      NNRCFor "t" (NNRCGroupBy "g" nil j) body.

    (* TPC-H q17 in small *)
    Example group_join_swap_q17 :
      tgroup_join_swap_fun (join_swap_ex_query join_swap_ex_join join_swap_ex_sum)
      = join_swap_ex_query join_swap_ex_swapped join_swap_ex_sum.
    Proof. reflexivity. Qed.

    (* the result is not swapped again *)
    Example group_join_swap_twice :
      let e := join_swap_ex_query join_swap_ex_swapped join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_no_constant_lookup :
      let j := join_swap_ex "x" "y" (T "lineitem")
                            (lookup_ "partkey" (T "part") (left_ (V "h"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_not_a_table :
      let j := join_swap_ex "x" "y" (V "lines") join_swap_ex_wb in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_keyed_not_innermost :
      let j := join_swap_ex
                 "x" "y" (T "lineitem")
                 (lookup_ "partkey"
                          (lookup_ "brand" (T "part") (left_ (str "B23")))
                          (left_ (V "h"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_variable_key :
      let j := join_swap_ex
                 "x" "y" (T "lineitem")
                 (lookup_ "brand" (lookup_ "partkey" (T "part") (left_ (V "h")))
                          (left_ (V "brand"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_grouping_key :
      let e := NNRCFor "t" (NNRCGroupBy "g" ("price"::nil) join_swap_ex_join)
                       join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_returns_group :
      let e := join_swap_ex_query join_swap_ex_join (dot "g" (V "t")) in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_first_of_group :
      let e := join_swap_ex_query
                 join_swap_ex_join
                 (NNRCBinop OpBagNth (dot "g" (V "t")) (NNRCConst (dnat 0%Z))) in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_float_sum :
      let e := join_swap_ex_query
                 join_swap_ex_join
                 (NNRCUnop
                    OpFloatSum
                    (NNRCFor "r" (dot "g" (V "t")) (dot "price" (V "r")))) in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_same_variable :
      let j := join_swap_ex "x" "x" (T "lineitem") join_swap_ex_wb in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_inner_table_reads_x :
      let j := join_swap_ex
                 "x" "y" (T "lineitem")
                 (lookup_ "brand"
                          (lookup_ "partkey" (dot "parts" (V "x")) (left_ (V "h")))
                          (left_ (str "B23"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    (* evaluation on two constant tables: the two joins give the same rows in
       another order, the two queries the same value *)
    Definition join_swap_ex_tables : bindings :=
      let line k n :=
          drec (("partkey", dleft (dnat k)) :: ("price", dnat n) :: nil) in
      let part b k :=
          drec (("brand", dleft (dstring b)) :: ("partkey", dleft (dnat k)) :: nil) in
      ("lineitem",
       dcoll (line 1%Z 10%Z :: line 2%Z 20%Z :: line 1%Z 30%Z :: line 3%Z 40%Z :: nil))
        :: ("part",
            dcoll (part "B23" 2%Z :: part "B23" 1%Z :: part "B45" 3%Z :: nil))
        :: nil.

    Example group_join_swap_eval_joins (h:brand_relation_t) :
      let price n := drec (("price", dnat n) :: nil) in
      @nnrc_eval _ h join_swap_ex_tables nil join_swap_ex_join
      = Some (dcoll (price 10%Z :: price 20%Z :: price 30%Z :: nil))
      /\ @nnrc_eval _ h join_swap_ex_tables nil join_swap_ex_swapped
         = Some (dcoll (price 20%Z :: price 10%Z :: price 30%Z :: nil)).
    Proof. split; reflexivity. Qed.

    Example group_join_swap_eval_queries (h:brand_relation_t) :
      let e := join_swap_ex_query join_swap_ex_join join_swap_ex_sum in
      @nnrc_eval _ h join_swap_ex_tables nil e = Some (dcoll (dnat 60%Z :: nil))
      /\ @nnrc_eval _ h join_swap_ex_tables nil (tgroup_join_swap_fun e)
         = Some (dcoll (dnat 60%Z :: nil)).
    Proof. split; reflexivity. Qed.

  End examples.

End NNRCJoinSwap.
