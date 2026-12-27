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

(* Test cases for the JavaScript runtime: random arguments for each runtime
   operator, with the result of the evaluation function extracted from Rocq
   (ejson_runtime_eval).  check.js runs the runtime on them.

   Output: one JSON object per line.  The first one gives the brand hierarchy,
   the others are cases {"op": name, "args": [v, ...], "expected": v}, without
   "expected" when Rocq returns None.  The last lines are sequences of calls
   (see [sequence]).  Values are encoded as JSON, except:
   - big integers:  {"$nat": "12"}
   - floats:        {"$float": "1.5"}, also "-0", "NaN", "Infinity", "-Infinity"
   - collections:   arrays
   Record keys of compiled queries never start with a single "$", so these
   cannot be confused with records.  Dates are written as the runtime
   represents them, {"$foreign": {"$date": {...}}}, with plain numbers. *)

open Qcert_lib
open EJson
open EJsonRuntimeOperators
open EnhancedData
open EnhancedEJson
open SqlDateComponent
open UriComponent

let cases_per_operator = 400

(* Brand hierarchy (sub, super), transitively closed as Rocq requires. *)
let hierarchy = [ ("B", "A"); ("C", "B"); ("C", "A") ]

(** Encoding *)

let quote s =
  let b = Buffer.create 16 in
  let add = function
    | ('"' | '\\') as c -> Buffer.add_char b '\\'; Buffer.add_char b c
    | c when c < ' ' -> Printf.bprintf b "\\u%04x" (Char.code c)
    | c -> Buffer.add_char b c
  in
  Buffer.add_char b '"';
  String.iter add s;
  Buffer.add_char b '"';
  Buffer.contents b

let float_string f =
  if Float.is_nan f then "NaN"
  else if f = Float.infinity then "Infinity"
  else if f = Float.neg_infinity then "-Infinity"
  else Printf.sprintf "%.17g" f

let list f l = "[" ^ String.concat "," (List.map f l) ^ "]"

let obj fields =
  "{" ^ String.concat "," (List.map (fun (k, v) -> quote k ^ ":" ^ v) fields) ^ "}"

let rec json = function
  | Coq_ejnull -> "null"
  | Coq_ejbool b -> string_of_bool b
  | Coq_ejbigint n -> obj [ ("$nat", quote (string_of_int n)) ]
  | Coq_ejnumber f -> obj [ ("$float", quote (float_string f)) ]
  | Coq_ejstring s -> quote s
  | Coq_ejarray l -> list json l
  | Coq_ejobject r -> obj (List.map (fun (k, v) -> (k, json v)) r)
  | Coq_ejforeign (Coq_enhancedsqldate d) ->
    let field f = string_of_int (f d) in
    let date =
      obj [ ("day", field Sql_date_component.get_day);
            ("month", field Sql_date_component.get_month);
            ("year", field Sql_date_component.get_year) ]
    in
    obj [ ("$foreign", obj [ ("$date", date) ]) ]
  | Coq_ejforeign (Coq_enhancedsqldateperiod _) -> failwith "period values are not encoded"

(** Random values.  Small domains, so that equal values are frequent. *)

(* Our own generator, since the one of Random changed with OCaml 5 and the
   cases must not depend on the compiler.  A linear congruential generator
   modulo 2^48 (the constants of drand48), whose high bits are used. *)
let state = ref 2024
let int n =
  state := ((0x5DEECE66D * !state) + 0xB) land ((1 lsl 48) - 1);
  (!state lsr 16) mod n

let chance percent = int 100 < percent
let pick l = List.nth l (int (List.length l))
let up_to n g = List.init (int (n + 1)) (fun _ -> g ())
let subset l = List.filter (fun _ -> chance 50) l

let shuffle l =
  List.map snd (List.sort compare (List.map (fun x -> (int 1000, x)) l))

(* Extracted integers are OCaml native ints: operands are small enough that no
   operation overflows.  [factor] is for products.  The extracted toString takes
   time linear in the value of an integer, so the values of [atom], which it may
   print, stay small. *)
let index () = Coq_ejbigint (int 10 - 3)
let factor () = if chance 85 then index () else Coq_ejbigint (pick [ 100; -100; 1 lsl 30 ])
let nat () =
  if chance 85 then index ()
  else Coq_ejbigint (pick [ 1000; -1000; 1 lsl 31; (1 lsl 53) + 1; -(1 lsl 53) - 1 ])

let finite () =
  Coq_ejnumber
    (if chance 80 then pick [ 0.; 1.; -1.; 0.5; 2.5; -2.5; 100. ]
     else pick [ -0.; 0.1; 0.2; 0.3; 1e16; 1e-7; 1e21 ])
let number () =
  if chance 90 then finite ()
  else Coq_ejnumber (pick [ Float.nan; Float.infinity; Float.neg_infinity ])

let string () =
  Coq_ejstring
    (pick [ ""; "a"; "b"; "ab"; "ba"; "abc"; "A"; "a.c"; "a%"; "_b"; "a\nb"; "(a)*"; "\xc3\xa9" ])

let bool () = Coq_ejbool (chance 50)

let date () =
  let d = Sql_date_component.date_from_parts (1999 + int 3) (1 + int 12) (1 + int 28) in
  Coq_ejforeign (Coq_enhancedsqldate d)

let strings l = Coq_ejarray (List.map (fun s -> Coq_ejstring s) l)

(* Records are sorted on their keys, as in all normalized values. *)
let keys = [ "B"; "a"; "b"; "c" ]
let record g = Coq_ejobject (List.map (fun k -> (k, g ())) (subset keys))
let fields l = Coq_ejobject l
let brands () = subset [ "A"; "Any"; "B"; "C"; "D" ]

let atom () =
  match int 7 with
  | 0 -> Coq_ejnull
  | 1 -> Coq_ejbigint (pick [ -100; -1; 0; 1; 2; 3; 100000 ])
  | 2 -> number ()
  | 3 -> bool ()
  | 4 -> date ()
  | _ -> string ()

let rec value depth =
  if depth = 0 || chance 50 then atom ()
  else
    let v () = value (depth - 1) in
    match int 5 with
    | 0 -> Coq_ejarray (up_to 3 v)
    | 1 -> record v
    | 2 -> sum (depth - 1)
    | 3 -> branded (depth - 1)
    | _ -> fields [ ("a", v ()) ]
and sum depth = fields [ (pick [ "$left"; "$right" ], value depth) ]
and branded depth = fields [ ("$class", strings (brands ())); ("$data", value depth) ]

(* The same value, with the elements of its collections in another order. *)
let rec reorder = function
  | Coq_ejarray l -> Coq_ejarray (shuffle (List.map reorder l))
  (* brand names are kept in their canonical order *)
  | Coq_ejobject r ->
    Coq_ejobject (List.map (fun (k, v) -> (k, if k = "$class" then v else reorder v)) r)
  | v -> v

(* A few values, to be drawn several times.  One is a reordering of another. *)
let pool g =
  let a = g () in
  let l = [ a; reorder a; g () ] in
  fun () -> pick l

let bag g = Coq_ejarray (up_to 5 g)
let mixed () = pool (fun () -> value 2)

(* Two values that are often equal, or equal up to the order of collections. *)
let pair g =
  let a = g () in
  [ a; (if chance 30 then a else if chance 30 then reorder a else g ()) ]

let two_bags () =
  let g = mixed () in
  let b1 = bag g in
  [ b1; bag g ]

let two g = let a = g () in [ a; g () ]

(* bagLookup: two fields and a few values, so that hits are frequent. *)
let scalar () =
  pick [ Coq_ejbigint 0; Coq_ejbigint 1; Coq_ejnumber 0.; Coq_ejnumber (-0.); Coq_ejnumber 1.;
         Coq_ejnumber Float.nan; Coq_ejstring ""; Coq_ejstring "1"; Coq_ejbool true;
         Coq_ejbool false; Coq_ejnull ]

let lookup_key () =
  let side () = pick [ "$left"; "$right" ] in
  match int 10 with
  | 0 | 1 | 2 | 3 -> scalar ()
  | 4 | 5 | 6 -> fields [ (side (), scalar ()) ]
  | 7 -> Coq_ejarray (up_to 2 scalar)
  | 8 -> fields [ ("a", scalar ()) ]
  | _ -> fields [ (side (), Coq_ejarray (up_to 2 scalar)) ]

(* Records with the fields "a" and "k"; one time in ten some may be missing. *)
let rows values =
  let complete = chance 90 in
  fun () ->
    let row = [ ("a", values ()); ("k", values ()) ] in
    fields (List.filter (fun _ -> complete || chance 50) row)

let field () = Coq_ejstring (pick [ "a"; "k" ])

(** Arguments of each operator, mostly in its domain.  A missing case is a
    compilation error (see the dune file). *)

let core_args = function
  | EJsonRuntimeEqual -> pair (mixed ())
  | EJsonRuntimeCompare -> if chance 50 then pair number else pair nat
  | EJsonRuntimeToString | EJsonRuntimeToText -> [ value 3 ]
  | EJsonRuntimeRecConcat | EJsonRuntimeRecMerge ->
    let g = mixed () in
    two (fun () -> record g)
  | EJsonRuntimeRecRemove | EJsonRuntimeRecDot ->
    [ record (mixed ()); Coq_ejstring (pick keys) ]
  | EJsonRuntimeRecProject -> [ record (mixed ()); strings (subset keys) ]
  | EJsonRuntimeArray -> up_to 3 (mixed ())
  | EJsonRuntimeArrayLength | EJsonRuntimeCount | EJsonRuntimeDistinct -> [ bag (mixed ()) ]
  | EJsonRuntimeArrayPush -> let g = mixed () in [ bag g; g () ]
  | EJsonRuntimeArrayAccess | EJsonRuntimeNth -> [ bag (mixed ()); index () ]
  | EJsonRuntimeEither | EJsonRuntimeToLeft | EJsonRuntimeToRight -> [ sum 2 ]
  | EJsonRuntimeUnbrand -> [ branded 2 ]
  | EJsonRuntimeCast -> [ strings (brands ()); branded 1 ]
  | EJsonRuntimeSingleton -> let g = mixed () in [ Coq_ejarray (up_to 2 g) ]
  | EJsonRuntimeFlatten ->
    let g = mixed () in
    [ bag (fun () -> bag g) ]
  | EJsonRuntimeUnion | EJsonRuntimeMinus | EJsonRuntimeMin | EJsonRuntimeMax -> two_bags ()
  | EJsonRuntimeContains -> let g = mixed () in [ g (); bag g ]
  | EJsonRuntimeBagLookup ->
    let values = pool lookup_key in
    [ bag (rows values); field (); (if chance 15 then lookup_key () else values ()) ]
  | EJsonRuntimeSort ->
    let criterion () = fields [ (pick [ "asc"; "desc" ], Coq_ejstring (pick [ "a"; "b" ])) ] in
    let row () =
      fields [ ("a", Coq_ejbigint (int 3 - 1)); ("b", string ()); ("c", index ()) ]
    in
    [ Coq_ejarray (up_to 2 criterion); bag (pool row) ]
  | EJsonRuntimeGroupBy ->
    (* nested collections in "b": the same elements in two orders *)
    let row () =
      let b = pick [ []; [ "x"; "y" ]; [ "y"; "x" ] ] in
      fields [ ("a", Coq_ejbigint (int 2)); ("b", strings b); ("c", index ()) ]
    in
    [ Coq_ejstring (pick [ "g"; "a"; "c" ]); strings (subset [ "a"; "b" ]); bag (pool row) ]
  | EJsonRuntimeGroupSum ->
    (* keys "a" and "b", sums of "c" and "k": one time in ten a row misses a
       field or holds something else.  The count and the sums may take the name
       of a key. *)
    let complete = chance 90 in
    let summed () = if complete || chance 90 then index () else string () in
    let row () =
      let b = pick [ []; [ "x"; "y" ]; [ "y"; "x" ] ] in
      let row = [ ("a", Coq_ejbigint (int 2)); ("b", strings b); ("c", summed ()); ("k", summed ()) ] in
      fields (List.filter (fun _ -> complete || chance 90) row)
    in
    let sums = if chance 10 then [ "a"; "c" ] else subset [ "c"; "k" ] in
    [ Coq_ejstring (pick [ "n"; "n"; "a"; "c" ]); strings (subset [ "a"; "b" ]); strings sums;
      bag (pool row) ]
  | EJsonRuntimeLength -> [ string () ]
  | EJsonRuntimeSubstring -> [ string (); index (); index () ]
  | EJsonRuntimeSubstringEnd -> [ string (); index () ]
  | EJsonRuntimeStringJoin -> [ string (); bag (pool string) ]
  | EJsonRuntimeLike ->
    let pattern = String.concat "" (up_to 3 (fun () -> pick [ "a"; "b"; "."; "("; "%"; "_" ])) in
    [ Coq_ejstring (if chance 10 then "a_b" else pattern); string () ]
  | EJsonRuntimeNatLt | EJsonRuntimeNatLe | EJsonRuntimeNatPlus | EJsonRuntimeNatMinus
  | EJsonRuntimeNatDiv | EJsonRuntimeNatRem | EJsonRuntimeNatMinPair | EJsonRuntimeNatMaxPair ->
    two nat
  | EJsonRuntimeNatMult -> two factor
  | EJsonRuntimeNatAbs | EJsonRuntimeNatLog2 | EJsonRuntimeNatSqrt | EJsonRuntimeFloatOfNat ->
    [ nat () ]
  | EJsonRuntimeNatSum | EJsonRuntimeNatMin | EJsonRuntimeNatMax | EJsonRuntimeNatArithMean ->
    [ bag nat ]
  | EJsonRuntimeFloatSum | EJsonRuntimeFloatArithMean
  | EJsonRuntimeFloatMin | EJsonRuntimeFloatMax -> [ bag number ]
  | EJsonRuntimeNatOfFloat -> [ finite () ]
  | EJsonRuntimeForeign _ -> invalid_arg "core_args"

let date_args = function
  | EJsonRuntimeDateFromString ->
    [ Coq_ejstring (pick [ "2000-01-05"; "2000-1-5"; "1999-12-31"; "2024-02-29"; "abc" ]) ]
  | EJsonRuntimeDateGetYear | EJsonRuntimeDateGetMonth | EJsonRuntimeDateGetDay -> [ date () ]
  | EJsonRuntimeDateNe | EJsonRuntimeDateLt | EJsonRuntimeDateLe
  | EJsonRuntimeDateGt | EJsonRuntimeDateGe -> pair date
  | EJsonRuntimeDateSetYear -> [ date (); Coq_ejbigint (pick [ 1; 1999; 2024 ]) ]
  | EJsonRuntimeDateSetMonth -> [ date (); Coq_ejbigint (pick [ 0; 1; 2; 12; 13 ]) ]
  | EJsonRuntimeDateSetDay -> [ date (); Coq_ejbigint (pick [ 0; 1; 28; 31; 32 ]) ]
  | EJsonRuntimePeriodFromString | EJsonRuntimePeriodPlus
  | EJsonRuntimePeriodMinus | EJsonRuntimePeriodBetween -> invalid_arg "date_args"

let uri_args = function
  | EJsonRuntimeUriEncode | EJsonRuntimeUriDecode ->
    [ Coq_ejstring (pick [ ""; "abc"; "a b"; "a/b?c=d&e"; "!*'()"; "a%20b"; "%41"; "%"; "\xc3\xa9" ]) ]

(* Operators that are not tested, and why. *)
let not_covered = function
  | EJsonRuntimeForeign (Coq_enhanced_ejson_sql_date
                           (EJsonRuntimePeriodFromString | EJsonRuntimePeriodPlus
                           | EJsonRuntimePeriodMinus | EJsonRuntimePeriodBetween)) ->
    Some "periods have no OCaml implementation or no common representation"
  | _ -> None

let args = function
  | EJsonRuntimeForeign (Coq_enhanced_ejson_sql_date op) -> date_args op
  | EJsonRuntimeForeign (Coq_enhanced_ejson_uri op) -> uri_args op
  | op -> core_args op

(* Keep this list in step with the constructors. *)
let operators =
  [ EJsonRuntimeEqual; EJsonRuntimeCompare; EJsonRuntimeToString; EJsonRuntimeToText;
    EJsonRuntimeRecConcat; EJsonRuntimeRecMerge; EJsonRuntimeRecRemove;
    EJsonRuntimeRecProject; EJsonRuntimeRecDot;
    EJsonRuntimeArray; EJsonRuntimeArrayLength; EJsonRuntimeArrayPush;
    EJsonRuntimeArrayAccess;
    EJsonRuntimeEither; EJsonRuntimeToLeft; EJsonRuntimeToRight;
    EJsonRuntimeUnbrand; EJsonRuntimeCast;
    EJsonRuntimeDistinct; EJsonRuntimeSingleton; EJsonRuntimeFlatten; EJsonRuntimeUnion;
    EJsonRuntimeMinus; EJsonRuntimeMin; EJsonRuntimeMax; EJsonRuntimeNth;
    EJsonRuntimeCount; EJsonRuntimeContains; EJsonRuntimeSort; EJsonRuntimeGroupBy;
    EJsonRuntimeLength; EJsonRuntimeSubstring; EJsonRuntimeSubstringEnd;
    EJsonRuntimeStringJoin; EJsonRuntimeLike;
    EJsonRuntimeNatLt; EJsonRuntimeNatLe; EJsonRuntimeNatPlus; EJsonRuntimeNatMinus;
    EJsonRuntimeNatMult; EJsonRuntimeNatDiv; EJsonRuntimeNatRem; EJsonRuntimeNatAbs;
    EJsonRuntimeNatLog2; EJsonRuntimeNatSqrt; EJsonRuntimeNatMinPair;
    EJsonRuntimeNatMaxPair; EJsonRuntimeNatSum; EJsonRuntimeNatMin; EJsonRuntimeNatMax;
    EJsonRuntimeNatArithMean; EJsonRuntimeFloatOfNat;
    EJsonRuntimeFloatSum; EJsonRuntimeFloatArithMean; EJsonRuntimeFloatMin;
    EJsonRuntimeFloatMax; EJsonRuntimeNatOfFloat ]
  @ List.map (fun op -> EJsonRuntimeForeign (Coq_enhanced_ejson_sql_date op))
    [ EJsonRuntimeDateFromString; EJsonRuntimeDateGetYear; EJsonRuntimeDateGetMonth;
      EJsonRuntimeDateGetDay; EJsonRuntimeDateNe; EJsonRuntimeDateLt; EJsonRuntimeDateLe;
      EJsonRuntimeDateGt; EJsonRuntimeDateGe; EJsonRuntimeDateSetYear;
      EJsonRuntimeDateSetMonth; EJsonRuntimeDateSetDay; EJsonRuntimePeriodFromString;
      EJsonRuntimePeriodPlus; EJsonRuntimePeriodMinus; EJsonRuntimePeriodBetween ]
  @ List.map (fun op -> EJsonRuntimeForeign (Coq_enhanced_ejson_uri op))
    [ EJsonRuntimeUriEncode; EJsonRuntimeUriDecode ]
  (* last, so that adding it left the cases of the others as they were *)
  @ [ EJsonRuntimeBagLookup ]

(* Added after all the other cases, which this leaves as they were. *)
let later_operators = [ EJsonRuntimeGroupSum ]

(** Cases *)

(* The name of the function, as printed by the JavaScript backend. *)
let name op =
  string_of_ejson_runtime_op enhanced_foreign_ejson enhanced_foreign_ejson_runtime op

let eval op args =
  ejson_runtime_eval enhanced_foreign_ejson enhanced_foreign_ejson_runtime hierarchy op args

let call_fields op args expected =
  [ ("op", quote (name op)); ("args", list json args) ]
  @ match expected with None -> [] | Some v -> [ ("expected", json v) ]

let case op =
  (* one case in ten has arbitrary arguments, mostly outside the domain *)
  let args =
    let args = args op in
    if chance 10 then List.map (fun _ -> value 2) args else args
  in
  let expected =
    match op, args with
    (* Rocq does not say what float_truncate is on these. *)
    | EJsonRuntimeNatOfFloat, [ Coq_ejnumber f ] when not (Float.is_finite f) -> None
    | _ -> eval op args
  in
  obj (call_fields op args expected)

(* Sequences of calls on collections that share an array: the union of the
   longest one appends to its array in place, so that the older ones are then
   prefixes of the same array.  "on" is the number of the collection a call takes
   as argument "at" (0 by default); a union makes a new one.  All the expected
   results come from Rocq. *)
let shared start =
  let colls = ref [ start ] in
  let steps = ref [] in
  let call ?(before = []) on op after =
    let args = before @ (Coq_ejarray (List.nth !colls on) :: after) in
    let expected = eval op args in
    let at = if before = [] then [] else [ ("at", string_of_int (List.length before)) ] in
    steps :=
      obj (("on", string_of_int on) :: at @ call_fields op args expected) :: !steps;
    expected
  in
  let union on added =
    match call on EJsonRuntimeUnion [ Coq_ejarray added ] with
    | Some (Coq_ejarray l) -> colls := !colls @ [ l ]
    | _ -> failwith "union is defined on collections"
  in
  let line label =
    obj (label
         @ [ ("sequence", json (Coq_ejarray start));
             ("steps", "[" ^ String.concat "," (List.rev !steps) ^ "]") ])
  in
  let any () = int (List.length !colls) in
  (call, union, any, line)

(* bagLookup on such collections. *)
let sequence () =
  let values = pool lookup_key in
  let start = up_to 5 (rows values) in
  let call, union, any, line = shared start in
  let lookups () =
    for _ = 0 to int 3 do
      let on = any () in
      ignore (call on EJsonRuntimeBagLookup [ field (); values () ])
    done
  in
  let union on = union on (up_to 3 (rows values)) in
  lookups ();
  union 0;
  lookups ();
  union (int 2); (* in place on collection 1, a copy on collection 0 *)
  lookups ();
  line []

(* distinct and groupBy avoid comparing all pairs when every value has a key:
   bags of a few hundred elements with many duplicates, where some have none. *)

(* Values with a key.  Strings look like numbers or like parts of a key, and
   records differ by their sets of fields. *)
let text () =
  Coq_ejstring (pick [ ""; "1"; "01"; "-0"; "a"; "T"; "n"; "1:a"; "s1:a"; "f1;"; "}"; "{"; "\xc3\xa9" ])

let keyed_scalar () =
  match int 8 with
  | 0 -> Coq_ejbigint (int 30 - 5)
  | 1 ->
    Coq_ejnumber
      (pick [ 0.; -0.; 1.; -1.; 0.5; 100.; 1e21; Float.infinity; Float.neg_infinity ])
  | 2 -> text ()
  | 3 -> bool ()
  | 4 -> Coq_ejnull
  | 5 -> date ()
  | 6 -> Coq_ejbigint (int 2)
  | _ -> Coq_ejnumber (float_of_int (int 2))

let some_fields names g =
  fields (List.map (fun k -> (k, g ())) (subset names))

let sum_of g = fields [ (pick [ "$left"; "$right" ], g ()) ]

let rec keyed depth =
  if depth = 0 || chance 40 then keyed_scalar ()
  else
    let v () = keyed (depth - 1) in
    if chance 50 then sum_of v else some_fields [ "1"; "a"; "a1"; "b" ] v

(* Values without a key: NaN, and collections, whose order does not matter. *)
let unkeyed () =
  let nan () = Coq_ejnumber Float.nan in
  let coll () = Coq_ejarray (up_to 2 (fun () -> Coq_ejbigint (int 3))) in
  let v () = if chance 50 then nan () else coll () in
  match int 3 with
  | 0 -> v ()
  | 1 -> sum_of v
  | _ -> fields [ ("a", v ()); ("b", keyed_scalar ()) ]

let repeat n g = List.init n (fun _ -> g ())

(* A generator that draws from a few values of g, and their reorderings. *)
let few n g =
  let values = Array.of_list (repeat n g) in
  fun () ->
    let v = values.(int n) in
    if chance 20 then reorder v else v

(* One bag in three has values without a key, sometimes a single one. *)
let large g =
  let values = few (5 + int 60) g in
  let l = repeat (100 + int 300) values in
  match int 6 with
  | 0 ->
    let others = few 4 unkeyed in
    List.map (fun v -> if chance 10 then others () else v) l
  | 1 ->
    let at = int (List.length l) and other = unkeyed () in
    List.mapi (fun i v -> if i = at then other else v) l
  | _ -> l

let large_elements () =
  match int 6 with
  | 0 -> fun () -> Coq_ejbigint (int 1000)
  | 1 -> text
  | 2 -> fun () -> sum_of keyed_scalar
  | 3 -> fun () -> some_fields [ "a"; "b" ] keyed_scalar
  | _ -> fun () -> keyed 2

(* Rows with several fields to group by.  In some cases a field has values
   without a key. *)
let large_group_by () =
  let without_key = chance 30 in
  let complete = chance 90 in
  let column () =
    let values = few (2 + int 4) (fun () -> keyed 1) in
    if without_key && chance 40 then
      let others = few 3 unkeyed in
      fun () -> if chance 5 then others () else values ()
    else values
  in
  let a = column () and b = column () and k = column () and c = column () in
  let row () =
    let row = [ ("a", a ()); ("b", b ()); ("c", c ()); ("k", k ()) ] in
    fields (List.filter (fun _ -> complete || chance 90) row)
  in
  [ Coq_ejstring (pick [ "g"; "a"; "c" ]); strings (subset [ "a"; "b"; "k" ]);
    Coq_ejarray (repeat (100 + int 300) row) ]

(* contains indexes an array the second time it is tested: sequences of tests,
   some of values that only the longer collections have, on arrays that grow.
   The runtime only scans a bag of fewer than 8 elements: some arrays start
   below that length and grow past it.  One time in three, a union appends values without a key. *)
let contains_sequence () =
  let g = large_elements () in
  let early = few (2 + int 20) g and late = few (1 + int 10) g in
  let size = if chance 30 then int 8 else 8 + int 32 in
  let call, union, any, line = shared (repeat size early) in
  let value () =
    match int 10 with
    | 0 -> g ()
    | 1 -> unkeyed ()
    | 2 | 3 | 4 -> late ()
    | _ -> early ()
  in
  let tests () =
    for _ = 0 to 3 + int 6 do
      let on = any () in
      ignore (call ~before:[ value () ] on EJsonRuntimeContains [])
    done
  in
  let added () =
    let l = repeat (1 + int 8) (fun () -> if chance 50 then late () else early ()) in
    if chance 10 then unkeyed () :: l else l
  in
  tests ();
  for _ = 1 to 3 do
    union (any ()) (added ());
    tests ();
    ignore (call (any ()) EJsonRuntimeDistinct [])
  done;
  line [ ("label", quote "shared arrays") ]

(* bagLookup and contains on the same arrays, which keep the indexes of both.
   Half of the sequences look up first, the others test first. *)
let mixed_sequence () =
  let plain () =
    pick [ Coq_ejbigint 0; Coq_ejbigint 1; Coq_ejnumber 0.; Coq_ejnumber (-0.);
           Coq_ejstring "1"; Coq_ejbool true; Coq_ejnull ]
  in
  let values =
    if chance 25 then pool lookup_key
    else few 4 (fun () -> if chance 30 then sum_of plain else plain ())
  in
  let row = rows values in
  let present = few 6 row in
  let size = if chance 30 then int 8 else 8 + int 16 in
  let call, union, any, line = shared (repeat size present) in
  let lookup on = ignore (call on EJsonRuntimeBagLookup [ field (); values () ]) in
  let test on =
    let v = if chance 70 then present () else row () in
    ignore (call ~before:[ v ] on EJsonRuntimeContains [])
  in
  let several op = for _ = 0 to int 3 do op (any ()) done in
  let first, second = if chance 50 then (lookup, test) else (test, lookup) in
  (* once, then the other, then the first again, on the same array *)
  first 0;
  second 0;
  first 0;
  second 0;
  for _ = 1 to 3 do
    union (any ()) (repeat (1 + int 6) (fun () -> if chance 70 then present () else row ()));
    let on = any () in
    first on;
    second on;
    several lookup;
    several test
  done;
  line [ ("label", quote "mixed use") ]

(* bagLookup only scans a bag of fewer than 8 elements, and records nothing:
   arrays that start below that length and grow past it one element at a time,
   each collection looked up several times on the same field, and tested by
   contains, before or after. *)
let short_sequence () =
  let values =
    few 3 (fun () ->
      pick [ Coq_ejbigint 0; Coq_ejbigint 1; Coq_ejstring "1"; Coq_ejbool true; Coq_ejnull ])
  in
  let row = rows values in
  let present = few 4 row in
  let size = if chance 60 then 7 else int 7 in
  let call, union, any, line = shared (repeat size present) in
  let key = field () in
  let lookup on = ignore (call on EJsonRuntimeBagLookup [ key; values () ]) in
  let test on =
    let v = if chance 70 then present () else row () in
    ignore (call ~before:[ v ] on EJsonRuntimeContains [])
  in
  let first, second = if chance 50 then (lookup, test) else (test, lookup) in
  let search on = first on; first on; second on; second on; first on in
  search 0;
  (* each union appends to the array of the previous one, in place *)
  for last = 1 to 5 do
    union (last - 1) [ present () ];
    search last;
    search (any ())
  done;
  (* appends in place or copies, depending on the collection *)
  union (any ()) (repeat (1 + int 3) present);
  search 6;
  search (any ());
  line [ ("label", quote "short bags") ]

(* As [large_group_by], with summed fields "c" and "d".  One time in ten some rows
   lack a summed field or hold something else than an integer. *)
let large_group_sum () =
  let without_key = chance 30 in
  let complete = chance 90 in
  let column () =
    let values = few (2 + int 4) (fun () -> keyed 1) in
    if without_key && chance 40 then
      let others = few 3 unkeyed in
      fun () -> if chance 5 then others () else values ()
    else values
  in
  let a = column () and b = column () and k = column () in
  let summed () = if complete || chance 99 then nat () else string () in
  let row () =
    let row = [ ("a", a ()); ("b", b ()); ("c", summed ()); ("d", summed ()); ("k", k ()) ] in
    fields (List.filter (fun _ -> complete || chance 99) row)
  in
  [ Coq_ejstring (pick [ "n"; "a"; "c" ]); strings (subset [ "a"; "b"; "k" ]);
    strings (subset [ "c"; "d" ]); Coq_ejarray (repeat (100 + int 300) row) ]

let large_cases = 100

let large_case op args =
  obj (("label", quote "large") :: call_fields op args (eval op args))

let () =
  let brand (sub, sup) = obj [ ("sub", quote sub); ("sup", quote sup) ] in
  print_endline (obj [ ("inheritance", list brand hierarchy) ]);
  List.iter
    (fun op ->
       match not_covered op with
       | Some why -> print_endline (obj [ ("op", quote (name op)); ("notCovered", quote why) ])
       | None ->
         for _ = 1 to cases_per_operator do print_endline (case op) done)
    operators;
  for _ = 1 to cases_per_operator do print_endline (sequence ()) done;
  for _ = 1 to large_cases do
    let g = large_elements () in
    print_endline (large_case EJsonRuntimeDistinct [ Coq_ejarray (large g) ])
  done;
  for _ = 1 to large_cases do
    print_endline (large_case EJsonRuntimeGroupBy (large_group_by ()))
  done;
  for _ = 1 to cases_per_operator do print_endline (contains_sequence ()) done;
  for _ = 1 to cases_per_operator do print_endline (mixed_sequence ()) done;
  for _ = 1 to cases_per_operator do print_endline (short_sequence ()) done;
  List.iter
    (fun op -> for _ = 1 to cases_per_operator do print_endline (case op) done)
    later_operators;
  for _ = 1 to large_cases do
    print_endline (large_case EJsonRuntimeGroupSum (large_group_sum ()))
  done
