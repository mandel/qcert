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

Require Import List.
Require Import String.
Require Import ZArith.
Require Import Utils.
Require Import Bindings.
Require Import ForeignEJson.
Require Import EJson.

Section EJsonGroupBy.
  Context {foreign_ejson_model:Set}.
  Context {fejson:foreign_ejson foreign_ejson_model}.

  Import ListNotations.

  (* Alternate semantics, using nested loop -- closer to NRC encoding of group by *)

  (* Note: split the proof in two:
       - define a nested-loop based group-by
       - prove that nested-loop based group-by is equivalent to Louis' group-by
       - prove that nested NRC group-by is same as nested-loop group-by
   *)

  (* key eval. there are really two forms. one form is symmetric,
     while the other works when the key computation has been split in two
     phases. which one to use depends on the group-by algorithm *)

  Definition ejson_key_is_eq_r (eval_key: @ejson foreign_ejson_model -> option ejson) (d1 d2:@ejson foreign_ejson_model) : option bool :=
    olift2 (fun x y => if ejson_eq_dec x y then Some true else Some false)
           (eval_key d1)
           (Some d2).

  Definition ejson_group_of_key (eval_key: ejson -> option ejson) (k:ejson) (l: list ejson) :=
    (lift_filter (fun d => ejson_key_is_eq_r eval_key d k) l).

  Definition ejson_group_by_nested_eval (eval_key: ejson -> option ejson) (l: list ejson) : option (list (ejson * (list ejson))) :=
    let dupkeys := lift_map (fun d => eval_key d) l in
    let keys := lift bdistinct dupkeys in
    olift (lift_map (fun k => olift (fun group => Some (k, group)) (ejson_group_of_key eval_key k l))) keys.

  Definition ejson_group_to_partitions (g:string) (group: @ejson foreign_ejson_model * list ejson) : option ejson :=
    match ejson_is_record (fst group) with
    | Some keys =>
      Some (ejobject (rec_concat_sort keys [(g, ejarray (snd group))]))
    | _ => None
    end.

  Definition ejson_to_partitions (g:string) (l: list (ejson * list ejson)) :=
    lift_map (ejson_group_to_partitions g) l.

  Definition ejson_group_by_nested_eval_keys_partition
             (g:string) (eval_keys:ejson -> option ejson) (l: list ejson) : option (list ejson) :=
    olift (ejson_to_partitions g) (ejson_group_by_nested_eval eval_keys l).

  Section tableform.
    Definition ejson_group_by_nested_eval_table
               (g:string) (sl:list string) (l:list ejson) : option (list ejson) :=
      ejson_group_by_nested_eval_keys_partition
        g
        (fun j =>
           match ejson_is_record j with
           | Some r => Some (ejobject (rproject r sl))
           | _ => None
           end) l.

  End tableform.

  (** Grouped sums: for each group of an array of records, the key fields, the
      sums of the given integer fields, and the number of rows *)
  Definition ejson_group_sum_fields (sl:list string) (rows:list (@ejson foreign_ejson_model))
    : option (list (string * (@ejson foreign_ejson_model))) :=
    lift_map (fun s =>
                lift (fun z => (s, ejbigint (fold_right Z.add 0%Z z)))
                     (olift ejson_bigints
                            (lift_map (fun j => match ejson_is_record j with
                                                | Some r => edot r s
                                                | None => None
                                                end) rows))) sl.

  Definition ejson_group_sum_of_group
             (cn:string) (sl:list string) (kg : @ejson foreign_ejson_model * list ejson) : option ejson :=
    match ejson_is_record (fst kg) with
    | Some keys =>
      lift (fun sums =>
              ejobject (rec_concat_sort
                          (rec_concat_sort keys sums)
                          [(cn, ejbigint (Z.of_nat (List.length (snd kg))))]))
           (ejson_group_sum_fields sl (snd kg))
    | None => None
    end.

  Definition ejson_group_sum (cn:string) (kl sl:list string) (l:list (@ejson foreign_ejson_model))
    : option (list ejson) :=
    olift (lift_map (ejson_group_sum_of_group cn sl))
          (ejson_group_by_nested_eval
             (fun j => match ejson_is_record j with
                       | Some r => Some (ejobject (rproject r kl))
                       | None => None
                       end) l).

End EJsonGroupBy.

