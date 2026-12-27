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

(** The sums of the body of a loop on groups:

    for t in groupby[g; ks](s) do
      ... natsum(flatten(for r in t.g do f)) ... count(t.g) ... t.k ...

    where [f] has no other free variable than [r], [k] is a key, and [t] is
    not used otherwise.  The body only needs, for each group, its keys, the
    sums and the number of rows.  This file has the analysis of the body,
    the new body, and the properties needed to replace the grouping by a
    grouping that computes the sums. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.

Section NNRCGroupSum.

  (** ** The analysis of the body and the new body *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** A sum over the rows of the group,
        [natsum(flatten(for r in t.g do f))], where [f] is closed but for
        [r]. *)
    Definition group_sum_match (t:var) (g:string) (e:nnrc)
      : option (var * nnrc) :=
      match e with
      | NNRCUnop OpNatSum
                 (NNRCUnop OpFlatten
                           (NNRCFor r (NNRCUnop (OpDot g') (NNRCVar t')) f)) =>
        if string_dec t' t then
          if string_dec g' g then
            if forallb (fun x => if string_dec x r then true else false)
                       (nnrc_free_vars f)
            then Some (r, f) else None
          else None
        else None
      | _ => None
      end.

    (** [count(t.g)] *)
    Definition group_count_match (t:var) (g:string) (e:nnrc) : bool :=
      match e with
      | NNRCUnop OpCount (NNRCUnop (OpDot g') (NNRCVar t')) =>
        if string_dec t' t then
          if string_dec g' g then true else false
        else false
      | _ => false
      end.

    (** The field [k] if [u e1] reads [t.k] *)
    Definition group_sum_read (t:var) (u:unary_op) (e1:nnrc) : option string :=
      match u, e1 with
      | OpDot k, NNRCVar x => if string_dec x t then Some k else None
      | _, _ => None
      end.

    (** The sums of a body, outside of the binders of [t] *)
    Fixpoint group_sum_collect (t:var) (g:string) (e:nnrc)
      : list (var * nnrc) :=
      match group_sum_match t g e with
      | Some a => a :: nil
      | None =>
        match e with
        | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ => nil
        | NNRCBinop _ e1 e2 =>
          group_sum_collect t g e1 ++ group_sum_collect t g e2
        | NNRCUnop _ e1 => group_sum_collect t g e1
        | NNRCLet x e1 e2 | NNRCFor x e1 e2 =>
          group_sum_collect t g e1
          ++ (if string_dec x t then nil else group_sum_collect t g e2)
        | NNRCIf e1 e2 e3 =>
          group_sum_collect t g e1 ++ group_sum_collect t g e2
          ++ group_sum_collect t g e3
        | NNRCEither ed xl el xr er =>
          group_sum_collect t g ed
          ++ (if string_dec xl t then nil else group_sum_collect t g el)
          ++ (if string_dec xr t then nil else group_sum_collect t g er)
        | NNRCGroupBy _ _ e1 => group_sum_collect t g e1
        end
      end.

    Definition group_sum_agg_dec (a b:var * nnrc) : {a = b} + {a <> b}.
    Proof.
      decide equality.
      - apply nnrc_eqdec.
      - apply string_dec.
    Defined.

    (** The field that holds a sum: the first entry with the same loop
        variable and the same text *)
    Fixpoint group_sum_field
             (naggs:list (string * (var * nnrc))) (a:var * nnrc)
      : option string :=
      match naggs with
      | nil => None
      | (n, b) :: naggs' =>
        if group_sum_agg_dec b a then Some n else group_sum_field naggs' a
      end.

    (** The body over the new groups; [None] when [t] is used in another way
        or bound again *)
    Fixpoint group_sum_body
             (t:var) (g cn:string) (kl:list string)
             (naggs:list (string * (var * nnrc))) (e:nnrc) : option nnrc :=
      match group_sum_match t g e with
      | Some a =>
        lift (fun n => NNRCUnop (OpDot n) (NNRCVar t)) (group_sum_field naggs a)
      | None =>
        if group_count_match t g e then Some (NNRCUnop (OpDot cn) (NNRCVar t))
        else
          match e with
          | NNRCGetConstant _ | NNRCConst _ => Some e
          | NNRCVar x => if string_dec x t then None else Some e
          | NNRCBinop b e1 e2 =>
            lift2 (NNRCBinop b)
                  (group_sum_body t g cn kl naggs e1)
                  (group_sum_body t g cn kl naggs e2)
          | NNRCUnop u e1 =>
            match group_sum_read t u e1 with
            | Some k => if in_dec string_dec k kl then Some e else None
            | None => lift (NNRCUnop u) (group_sum_body t g cn kl naggs e1)
            end
          | NNRCLet x e1 e2 =>
            if string_dec x t then None
            else lift2 (NNRCLet x)
                       (group_sum_body t g cn kl naggs e1)
                       (group_sum_body t g cn kl naggs e2)
          | NNRCFor x e1 e2 =>
            if string_dec x t then None
            else lift2 (NNRCFor x)
                       (group_sum_body t g cn kl naggs e1)
                       (group_sum_body t g cn kl naggs e2)
          | NNRCIf e1 e2 e3 =>
            match group_sum_body t g cn kl naggs e1,
                  group_sum_body t g cn kl naggs e2,
                  group_sum_body t g cn kl naggs e3 with
            | Some e1', Some e2', Some e3' => Some (NNRCIf e1' e2' e3')
            | _, _, _ => None
            end
          | NNRCEither ed xl el xr er =>
            if string_dec xl t then None
            else if string_dec xr t then None
                 else match group_sum_body t g cn kl naggs ed,
                            group_sum_body t g cn kl naggs el,
                            group_sum_body t g cn kl naggs er with
                      | Some ed', Some el', Some er' =>
                        Some (NNRCEither ed' xl el' xr er')
                      | _, _, _ => None
                      end
          | NNRCGroupBy g' sl e1 =>
            lift (NNRCGroupBy g' sl) (group_sum_body t g cn kl naggs e1)
          end
      end.

    (** One row for the grouping operator: the keys of the row, and for each
        sum its value on that row *)
    Definition group_sum_row
               (t:var) (kl:list string)
               (naggs:list (string * (var * nnrc))) : nnrc :=
      fold_left
        (fun acc na =>
           NNRCBinop
             OpRecConcat acc
             (NNRCUnop (OpRec (fst na))
                       (NNRCLet (fst (snd na)) (NNRCVar t)
                                (NNRCUnop OpNatSum (snd (snd na))))))
        naggs (NNRCUnop (OpRecProject kl) (NNRCVar t)).

    Definition group_sum_names (n:nat) : list string :=
      map (fun i => append "sum$" (nat_to_string10 i)) (seq 0 n).

    Definition group_sum_count_name : string := "count$".

    (** *** Inversion lemmas *)

    Lemma group_sum_match_inv t g e r f :
      group_sum_match t g e = Some (r, f) ->
      e = NNRCUnop OpNatSum
                   (NNRCUnop OpFlatten
                             (NNRCFor r (NNRCUnop (OpDot g) (NNRCVar t)) f))
      /\ (forall x, In x (nnrc_free_vars f) -> x = r).
    Proof.
      unfold group_sum_match; intros eqq.
      destruct e; try discriminate eqq.
      destruct u; try discriminate eqq.
      destruct e; try discriminate eqq.
      destruct u; try discriminate eqq.
      destruct e; try discriminate eqq.
      destruct e1; try discriminate eqq.
      destruct u; try discriminate eqq.
      destruct e1; try discriminate eqq.
      destruct (string_dec v0 t); try discriminate eqq.
      destruct (string_dec s g); try discriminate eqq.
      match type of eqq with
      | (if ?c then _ else _) = _ => destruct c eqn:eqf; try discriminate eqq
      end.
      inversion eqq; subst; split; [reflexivity| ].
      rewrite forallb_forall in eqf.
      intros x inx.
      specialize (eqf x inx).
      destruct (string_dec x r); [assumption|discriminate].
    Qed.

    Lemma group_count_match_inv t g e :
      group_count_match t g e = true ->
      e = NNRCUnop OpCount (NNRCUnop (OpDot g) (NNRCVar t)).
    Proof.
      unfold group_count_match; intros eqq.
      destruct e; try discriminate eqq.
      destruct u; try discriminate eqq.
      destruct e; try discriminate eqq.
      destruct u; try discriminate eqq.
      destruct e; try discriminate eqq.
      destruct (string_dec v t); try discriminate eqq.
      destruct (string_dec s g); try discriminate eqq.
      subst; reflexivity.
    Qed.

    Lemma group_sum_read_inv t u e1 k :
      group_sum_read t u e1 = Some k ->
      u = OpDot k /\ e1 = NNRCVar t.
    Proof.
      unfold group_sum_read; intros eqq.
      destruct u; try discriminate eqq.
      destruct e1; try discriminate eqq.
      destruct (string_dec v t); try discriminate eqq.
      inversion eqq; subst; auto.
    Qed.

    Lemma group_sum_field_In naggs a n :
      group_sum_field naggs a = Some n ->
      In (n, a) naggs.
    Proof.
      induction naggs as [|[m b] naggs IH]; simpl; [discriminate| ].
      destruct (group_sum_agg_dec b a); intros eqq.
      - inversion eqq; subst; auto.
      - auto.
    Qed.

  End rewrite.

  (** ** Records *)

  Lemma group_sum_edot_concat {A} (a b:list (string*A)) x :
    edot (rec_concat_sort a b) x
    = match edot b x with
      | Some y => Some y
      | None => edot a x
      end.
  Proof.
    unfold edot, rec_concat_sort.
    rewrite (assoc_lookupr_drec_sort (a++b) x).
    apply assoc_lookupr_app.
  Qed.

  Lemma group_sum_edot_nin {A} (a:list (string*A)) x :
    ~ In x (domain a) ->
    edot a x = None.
  Proof.
    intros nin.
    apply assoc_lookupr_nin_none; trivial.
  Qed.

  Lemma group_sum_edot_single {A} (a b:string) (v:A) :
    a <> b ->
    edot ((b,v)::nil) a = None.
  Proof.
    intros neq.
    apply group_sum_edot_nin; simpl; intuition congruence.
  Qed.

  Lemma group_sum_edot_rproject {A} (r:list (string*A)) ks k :
    In k ks ->
    edot (rproject r ks) k = edot r k.
  Proof.
    intros ink.
    unfold edot.
    induction r as [|[a v] r IHr]; [reflexivity| ].
    unfold rproject; cbn [filter fst]; fold (rproject r ks).
    destruct (in_dec string_dec a ks) as [ina|nina].
    - cbn [assoc_lookupr]; rewrite IHr; reflexivity.
    - cbn [assoc_lookupr]; rewrite IHr.
      destruct (assoc_lookupr ODT_eqdec r k); trivial.
      destruct (ODT_eqdec k a) as [e| ]; trivial.
      red in e; subst a; tauto.
  Qed.

  (* a projection is not changed by fields outside of the projection *)
  Lemma group_sum_rproject_concat {A} (r s:list (string*A)) kl :
    is_list_sorted ODT_lt_dec (domain r) = true ->
    (forall x, In x (domain s) -> ~ In x kl) ->
    rproject (rec_concat_sort (rproject r kl) s) kl = rproject r kl.
  Proof.
    intros sorted disj.
    unfold rec_concat_sort.
    rewrite rproject_rec_sort_commute.
    rewrite rproject_app.
    assert (nil_s:rproject s kl = nil).
    { clear sorted; induction s as [|[a v] s IHs]; [reflexivity| ].
      unfold rproject; cbn [filter fst]; fold (rproject s kl).
      destruct (in_dec string_dec a kl) as [ina|nina].
      - elim (disj a); simpl; auto.
      - apply IHs; intros; apply disj; simpl; auto. }
    rewrite nil_s, app_nil_r.
    assert (idem:rproject (rproject r kl) kl = rproject r kl).
    { clear; induction r as [|[a v] r IHr]; [reflexivity| ].
      unfold rproject; cbn [filter fst]; fold (rproject r kl).
      destruct (in_dec string_dec a kl) as [ina|nina].
      - cbn [filter fst].
        destruct (in_dec string_dec a kl); [ |tauto].
        f_equal; exact IHr.
      - exact IHr. }
    rewrite idem.
    rewrite <- rproject_rec_sort_commute.
    rewrite sort_sorted_is_id by exact sorted.
    reflexivity.
  Qed.

  (** Reading the fields of a group of the grouping operator *)

  Lemma group_sum_new_key {A} (K S:list (string*A)) kl cn k (c:A) :
    In k kl ->
    (forall x, In x kl -> ~ In x (domain S)) ->
    ~ In cn kl ->
    edot (rec_concat_sort (rec_concat_sort K S) ((cn,c)::nil)) k = edot K k.
  Proof.
    intros ink disj ncn.
    rewrite group_sum_edot_concat.
    rewrite group_sum_edot_single by (intros ?; subst; tauto).
    rewrite group_sum_edot_concat.
    rewrite (group_sum_edot_nin S); auto.
  Qed.

  Lemma group_sum_new_field {A} (K S:list (string*A)) cn n (c v:A) :
    n <> cn ->
    edot S n = Some v ->
    edot (rec_concat_sort (rec_concat_sort K S) ((cn,c)::nil)) n = Some v.
  Proof.
    intros neq eqv.
    rewrite group_sum_edot_concat.
    rewrite group_sum_edot_single by trivial.
    rewrite group_sum_edot_concat.
    rewrite eqv; reflexivity.
  Qed.

  Lemma group_sum_new_count {A} (K:list (string*A)) cn (c:A) :
    edot (rec_concat_sort K ((cn,c)::nil)) cn = Some c.
  Proof.
    apply edot_fresh_concat_right_single.
  Qed.

  Lemma group_sum_old_key {A} (K:list (string*A)) kl g k (X:A) :
    In k kl ->
    ~ In g kl ->
    edot (rec_concat_sort K ((g,X)::nil)) k = edot K k.
  Proof.
    intros ink ng.
    rewrite group_sum_edot_concat.
    rewrite group_sum_edot_single by (intros ?; subst; tauto).
    reflexivity.
  Qed.

  Lemma group_sum_edot_const {A B} (l:list (string*B)) (v:A) n b :
    In (n,b) l ->
    edot (map (fun x => (fst x, v)) l) n = Some v.
  Proof.
    unfold edot.
    induction l as [|[m c] l IHl]; cbn [map fst assoc_lookupr In]; [tauto| ].
    intros inn.
    destruct (assoc_lookupr ODT_eqdec (map (fun x => (fst x, v)) l) n)
      as [w| ] eqn:eqw.
    - apply assoc_lookupr_in in eqw.
      apply in_map_iff in eqw.
      destruct eqw as [? [eqx ?]]; inversion eqx; reflexivity.
    - destruct inn as [eqq|inn].
      + inversion eqq; subst.
        destruct (ODT_eqdec n n); [reflexivity|congruence].
      + discriminate (IHl inn).
  Qed.

  (** ** Grouping commutes with a map that keeps the keys *)
  Section grouping.
    Context {fruntime:foreign_runtime}.
    Context (h:data -> data) (key key':data -> option data).

    Lemma group_sum_of_key_map k l :
      (forall d, In d l -> key' (h d) = key d) ->
      group_of_key key' k (map h l) = lift (map h) (group_of_key key k l).
    Proof.
      unfold group_of_key.
      induction l as [|d l IHl]; intros keq; [reflexivity| ].
      cbn [map lift_filter].
      unfold key_is_eq_r at 1 3.
      rewrite keq by (simpl; auto).
      rewrite IHl by (intros; apply keq; simpl; auto).
      match goal with
      | |- context [olift2 ?f ?x ?y] => destruct (olift2 f x y) as [c| ]
      end; [ |reflexivity].
      destruct (lift_filter (fun d0 => key_is_eq_r key d0 k) l);
        [ |reflexivity].
      destruct c; reflexivity.
    Qed.

    Lemma group_sum_group_by_map l :
      (forall d, In d l -> key' (h d) = key d) ->
      group_by_nested_eval key' (map h l)
      = lift (map (fun kg => (fst kg, map h (snd kg))))
             (group_by_nested_eval key l).
    Proof.
      intros keq.
      unfold group_by_nested_eval.
      assert (keys:lift_map key' (map h l) = lift_map key l).
      { clear -keq.
        induction l as [|d l IHl]; [reflexivity| ].
        cbn [map lift_map].
        rewrite keq by (simpl; auto).
        rewrite IHl by (intros; apply keq; simpl; auto).
        reflexivity. }
      replace (lift_map (fun d => key' d) (map h l))
        with (lift_map (fun d => key d) l) by (symmetry; exact keys).
      destruct (lift_map (fun d => key d) l) as [ks| ]; [ |reflexivity].
      cbn [lift olift].
      induction (bdistinct ks) as [|k ks' IHks]; [reflexivity| ].
      cbn [lift_map].
      rewrite group_sum_of_key_map by exact keq.
      rewrite IHks.
      destruct (group_of_key key k l); [ |reflexivity].
      cbn [lift olift].
      destruct (lift_map
                  (fun k0 => olift (fun group => Some (k0, group))
                                   (group_of_key key k0 l)) ks');
        reflexivity.
    Qed.

  End grouping.

  (** ** Sum of a flattened map *)
  Section sums.
    Context {fruntime:foreign_runtime}.

    (* the sum of a bag of numbers *)
    Definition group_sum_bag (d:data) : option Z :=
      match d with
      | dcoll ns => dsum ns
      | _ => None
      end.

    Definition group_sum_Z (l:list Z) : Z := fold_right Z.add 0%Z l.

    Lemma group_sum_dsum_app l1 l2 z1 z2 :
      dsum l1 = Some z1 ->
      dsum l2 = Some z2 ->
      dsum (l1 ++ l2) = Some (z1 + z2)%Z.
    Proof.
      revert z1.
      induction l1 as [|d l1 IHl1]; simpl; intros z1 eq1 eq2.
      - inversion eq1; subst; assumption.
      - destruct d; try discriminate eq1.
        apply some_lift in eq1; destruct eq1 as [y eqy ?]; subst z1.
        rewrite (IHl1 y eqy eq2); simpl.
        f_equal; apply Z.add_assoc.
    Qed.

    Lemma group_sum_flatten {A} (F:A -> option data) rows zs :
      lift_map (fun x => olift group_sum_bag (F x)) rows = Some zs ->
      exists bags flat,
        lift_map F rows = Some bags
        /\ oflatten bags = Some flat
        /\ dsum flat = Some (group_sum_Z zs).
    Proof.
      revert zs.
      induction rows as [|x rows IH]; simpl; intros zs eqq.
      - inversion eqq; subst.
        exists nil, nil; auto.
      - destruct (F x) as [d| ]; try discriminate eqq.
        cbn [olift] in eqq.
        destruct d as [ | | | | | ns | | | | | ]; try discriminate eqq.
        cbn [group_sum_bag] in eqq.
        destruct (dsum ns) as [z| ] eqn:eqz; try discriminate eqq.
        apply some_lift in eqq; destruct eqq as [zs' eqzs ?]; subst zs.
        destruct (IH _ eqzs) as [bags [flat [eqb [eqf eqs]]]].
        rewrite eqb.
        exists (dcoll ns :: bags), (ns ++ flat).
        repeat split.
        + apply oflatten_cons; assumption.
        + apply group_sum_dsum_app; assumption.
    Qed.

  End sums.

  (** ** The value of the new body on one group *)
  Section semantics.
    Context {fruntime:foreign_runtime}.
    Context (h:list (string*string)) (cenv:bindings).

    Local Notation cev env e :=
      (@nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e)).

    (* the value of the sum [a] on one row, and on all rows *)
    Definition group_sum_row_value (a:var * nnrc) (d:data) : option Z :=
      olift group_sum_bag (cev ((fst a, d)::nil) (snd a)).

    Definition group_sum_column (a:var * nnrc) (rows:list data) : option Z :=
      lift group_sum_Z (lift_map (group_sum_row_value a) rows).

    Lemma group_sum_eval_sum t g r f env (G:list (string*data)) rows z :
      lookup equiv_dec env t = Some (drec G) ->
      edot G g = Some (dcoll rows) ->
      (forall x, In x (nnrc_free_vars f) -> x = r) ->
      group_sum_column (r, f) rows = Some z ->
      cev env (NNRCUnop
                 OpNatSum
                 (NNRCUnop OpFlatten
                           (NNRCFor r (NNRCUnop (OpDot g) (NNRCVar t)) f)))
      = Some (dnat z).
    Proof.
      intros look eqg closed col.
      unfold group_sum_column in col.
      apply some_lift in col; destruct col as [zs eqzs ?]; subst z.
      unfold group_sum_row_value in eqzs; cbn [fst snd] in eqzs.
      destruct (group_sum_flatten _ _ _ eqzs) as [bags [flat [eqb [eqf eqs]]]].
      cbn [nnrc_to_nnrc_base nnrc_core_eval].
      unfold var in *.
      rewrite look; cbn [olift olift2 unary_op_eval].
      rewrite eqg.
      assert (eqm:
                lift_map
                  (fun d => nnrc_core_eval h cenv ((r,d)::env)
                                           (nnrc_to_nnrc_base f)) rows
                = Some bags).
      { rewrite <- eqb.
        apply lift_map_ext; intros d _.
        apply nnrc_core_eval_equiv_free_in_env; intros x inx.
        rewrite <- nnrc_to_nnrc_base_free_vars_same in inx.
        apply closed in inx; subst x.
        simpl.
        match goal with
        | |- context [if ?c then _ else _] =>
          destruct c as [_|bad]; [reflexivity|destruct bad; reflexivity]
        end. }
      rewrite eqm; cbn [lift olift unary_op_eval lift_oncoll].
      rewrite eqf; cbn [lift olift unary_op_eval lift_oncoll].
      rewrite eqs; reflexivity.
    Qed.

    Lemma group_sum_group_by_eval env g sl n env' n' :
      nnrc_core_eval h cenv env n = nnrc_core_eval h cenv env' n' ->
      nnrc_core_eval h cenv env (nnrc_group_by g sl n)
      = nnrc_core_eval h cenv env' (nnrc_group_by g sl n').
    Proof.
      intros eqq.
      destruct (nnrc_core_eval h cenv env n) as [d| ] eqn:eqd;
        symmetry in eqq;
        unfold nnrc_group_by; cbn [nnrc_core_eval]; rewrite eqd, eqq;
          reflexivity.
    Qed.

    Section body.
      Context (t:var) (g cn:string) (kl:list string).
      Context (naggs:list (string * (var * nnrc))).
      Context (K sums:list (string*data)) (rows:list data).

      Hypothesis g_nkl : ~ In g kl.
      Hypothesis cn_nkl : ~ In cn kl.
      Hypothesis kl_nsums : forall x, In x kl -> ~ In x (domain sums).
      Hypothesis cn_nnaggs : ~ In cn (map fst naggs).
      Hypothesis sums_ok :
        forall n a,
          In (n,a) naggs ->
          exists z,
            edot sums n = Some (dnat z) /\ group_sum_column a rows = Some z.

      Definition group_sum_old_group : data :=
        drec (rec_concat_sort K ((g, dcoll rows)::nil)).

      Definition group_sum_new_group : data :=
        drec (rec_concat_sort (rec_concat_sort K sums)
                              ((cn, dnat (Z_of_nat (List.length rows)))::nil)).

      (* two environments that only differ on the group *)
      Definition group_sum_envs (env env':bindings) : Prop :=
        lookup equiv_dec env t = Some group_sum_old_group
        /\ lookup equiv_dec env' t = Some group_sum_new_group
        /\ (forall x, x <> t ->
                      lookup equiv_dec env x = lookup equiv_dec env' x).

      Lemma group_sum_envs_cons env env' x d :
        x <> t ->
        group_sum_envs env env' ->
        group_sum_envs ((x,d)::env) ((x,d)::env').
      Proof.
        intros neq [look [look' others]].
        unfold group_sum_envs; simpl.
        match goal with
        | |- context [if ?c then _ else _] =>
          destruct c as [e|_]; [red in e; congruence| ]
        end.
        split; [exact look| ].
        split; [exact look'| ].
        intros y neqy.
        match goal with
        | |- context [if ?c then _ else _] => destruct c; auto
        end.
      Qed.

      Lemma group_sum_body_eval e : forall e' env env',
        group_sum_body t g cn kl naggs e = Some e' ->
        group_sum_envs env env' ->
        cev env' e' = cev env e.
      Proof.
        induction e; intros e' env env' eqb envs.
        - cbn in eqb; inversion eqb; reflexivity.
        - cbn in eqb.
          destruct (string_dec v t); inversion eqb; subst.
          destruct envs as [_ [_ others]].
          simpl; symmetry; apply others; trivial.
        - cbn in eqb; inversion eqb; reflexivity.
        - cbn in eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          cbn in eqb; inversion eqb; subst.
          simpl.
          rewrite (IHe1 e1' env env' eq_refl envs).
          rewrite (IHe2 e2' env env' eq_refl envs).
          reflexivity.
        - cbn [group_sum_body] in eqb.
          destruct (group_sum_match t g (NNRCUnop u e)) as [[r f]| ] eqn:ism.
          + (* a sum *)
            apply group_sum_match_inv in ism.
            destruct ism as [eqe closed].
            rewrite eqe.
            apply some_lift in eqb; destruct eqb as [n eqn ?]; subst e'.
            apply group_sum_field_In in eqn.
            destruct (sums_ok _ _ eqn) as [z [eqz col]].
            destruct envs as [look [look' others]].
            unfold group_sum_old_group, group_sum_new_group in look, look'.
            erewrite (group_sum_eval_sum t g r f env);
              [ |exact look|apply edot_fresh_concat_right_single
               |exact closed|exact col].
            cbn [nnrc_to_nnrc_base nnrc_core_eval].
            unfold var in *.
            rewrite look'; cbn [olift unary_op_eval].
            apply group_sum_new_field; trivial.
            intros ?; subst n.
            apply cn_nnaggs.
            apply (in_map fst) in eqn; exact eqn.
          + destruct (group_count_match t g (NNRCUnop u e)) eqn:isc.
            * (* the count *)
              apply group_count_match_inv in isc.
              rewrite isc.
              inversion eqb; subst e'.
              destruct envs as [look [look' others]].
              unfold group_sum_old_group, group_sum_new_group in look, look'.
              cbn [nnrc_to_nnrc_base nnrc_core_eval].
              unfold var in *.
              rewrite look, look'; cbn [olift unary_op_eval].
              rewrite group_sum_new_count.
              rewrite edot_fresh_concat_right_single.
              cbn [olift unary_op_eval].
              unfold ondcoll, bcount; reflexivity.
            * destruct (group_sum_read t u e) as [k| ] eqn:isr.
              -- (* a key *)
                destruct (in_dec string_dec k kl) as [ink| ];
                  inversion eqb; subst e'.
                apply group_sum_read_inv in isr.
                destruct isr as [? ?]; subst u e.
                destruct envs as [look [look' others]].
                unfold group_sum_old_group, group_sum_new_group in look, look'.
                cbn [nnrc_to_nnrc_base nnrc_core_eval].
                unfold var in *.
                rewrite look, look'; cbn [olift unary_op_eval].
                rewrite (group_sum_new_key K sums kl) by trivial.
                rewrite (group_sum_old_key K kl) by trivial.
                reflexivity.
              -- apply some_lift in eqb; destruct eqb as [e1' eq1 ?]; subst e'.
                 simpl.
                 rewrite (IHe e1' env env' eq1 envs).
                 reflexivity.
        - cbn in eqb.
          destruct (string_dec v t); try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          cbn in eqb; inversion eqb; subst.
          simpl.
          rewrite (IHe1 e1' env env' eq_refl envs).
          destruct (cev env e1); [ |reflexivity].
          apply IHe2; trivial.
          apply group_sum_envs_cons; trivial.
        - cbn in eqb.
          destruct (string_dec v t); try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          cbn in eqb; inversion eqb; subst.
          simpl.
          rewrite (IHe1 e1' env env' eq_refl envs).
          destruct (cev env e1) as [d| ]; [ |reflexivity].
          destruct d; trivial.
          f_equal.
          apply lift_map_ext; intros x _.
          apply IHe2; trivial.
          apply group_sum_envs_cons; trivial.
        - cbn in eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e3) as [e3'| ];
            try discriminate eqb.
          inversion eqb; subst.
          simpl.
          rewrite (IHe1 e1' env env' eq_refl envs).
          rewrite (IHe2 e2' env env' eq_refl envs).
          rewrite (IHe3 e3' env env' eq_refl envs).
          reflexivity.
        - cbn in eqb.
          destruct (string_dec v t); try discriminate eqb.
          destruct (string_dec v0 t); try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e3) as [e3'| ];
            try discriminate eqb.
          inversion eqb; subst.
          simpl.
          rewrite (IHe1 e1' env env' eq_refl envs).
          destruct (cev env e1) as [d| ]; [ |reflexivity].
          destruct d; trivial.
          + apply IHe2; trivial.
            apply group_sum_envs_cons; trivial.
          + apply IHe3; trivial.
            apply group_sum_envs_cons; trivial.
        - cbn in eqb.
          apply some_lift in eqb; destruct eqb as [e1' eq1 ?]; subst e'.
          cbn [nnrc_to_nnrc_base].
          apply group_sum_group_by_eval.
          apply (IHe e1' env env' eq1 envs).
      Qed.

    End body.

  End semantics.

  (** ** Types *)

  Section typing.
    Context {m:basic_model}.
    Context (τc:tbindings).

    (* the type of the sum [a] on rows of type [ρ] *)
    Definition group_sum_typed (ρ:rtype) (a:var * nnrc) : Prop :=
      nnrc_type τc ((fst a, ρ)::nil) (snd a) (Coll Nat).

    (* a sum in a typed body *)
    Lemma group_sum_match_type t g r f Γ τ {k τg pf} :
      lookup equiv_dec Γ t = Some (Rec k τg pf) ->
      forall ρ,
        tdot τg g = Some (Coll ρ) ->
        (forall x, In x (nnrc_free_vars f) -> x = r) ->
        nnrc_type τc Γ
                  (NNRCUnop
                     OpNatSum
                     (NNRCUnop OpFlatten
                               (NNRCFor r (NNRCUnop (OpDot g) (NNRCVar t)) f)))
                  τ ->
        group_sum_typed ρ (r, f).
    Proof.
      intros look ρ eqg closed ty.
      unfold nnrc_type in ty; cbn [nnrc_to_nnrc_base] in ty.
      invcs ty.
      match goal with [H:unary_op_type OpNatSum _ _ |- _] => invcs H end.
      match goal with
      | [H:nnrc_core_type _ _ (NNRCUnop OpFlatten _) _ |- _] => invcs H
      end.
      match goal with [H:unary_op_type OpFlatten _ _ |- _] => invcs H end.
      match goal with
      | [H:nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _] => invcs H
      end.
      match goal with
      | [H:nnrc_core_type _ _ (NNRCUnop (OpDot g) _) _ |- _] => invcs H
      end.
      match goal with [H:unary_op_type (OpDot g) _ _ |- _] => invcs H end.
      match goal with
      | [H:nnrc_core_type _ _ (NNRCVar t) _ |- _] => invcs H
      end.
      unfold var in *.
      match goal with
      | [H1:lookup equiv_dec Γ t = Some ?x,
         H2:lookup equiv_dec Γ t = Some ?y |- _] =>
        rewrite H1 in H2; invcs H2
      end.
      rtype_equalizer; subst.
      match goal with
      | [H1:tdot _ g = Some _ |- _] =>
        match type of H1 with
        | tdot ?l g = Some ?x => assert (eqx:x = Coll ρ) by congruence
        end
      end.
      match goal with
      | [H:nnrc_core_type _ ((r, ?τr)::Γ) (nnrc_to_nnrc_base f) ?τf |- _] =>
        rename H into tyf;
          assert (eqρ:τr = ρ) by
            (apply rtype_fequal;
             apply (f_equal (@proj1_sig _ _)) in eqx; simpl in eqx;
             inversion eqx; reflexivity);
          assert (eqf:τf = Coll Nat)
      end.
      { apply (proj1 (Coll_right_inv _ _)).
        match goal with
        | [H:proj1_sig _ = Coll₀ (proj1_sig ?x) |- _] =>
          rewrite H; do 2 f_equal; apply rtype_fequal; assumption
        end. }
      subst.
      unfold group_sum_typed, nnrc_type; cbn [fst snd].
      rewrite <- (app_nil_r Γ) in tyf.
      apply (nnrc_core_type_remove_almost_disjoint_env
               ((r, ρ)::nil) Γ nil) in tyf.
      - exact tyf.
      - intros x _ inx.
        rewrite <- nnrc_to_nnrc_base_free_vars_same in inx.
        apply closed in inx; subst; simpl; auto.
    Qed.

    Section types.
      Context (t:var) (g:string) (kl:list string).
      Context {k:record_kind} {τl:list (string*rtype)}
              {pf:is_list_sorted ODT_lt_dec (domain τl) = true}.

      Local Notation row_type := (Rec k τl pf).

      (* the fields of the type of a group of the grouping *)
      Definition group_sum_old_fields : list (string*rtype) :=
        rec_concat_sort (rproject τl kl) ((g, Coll row_type)::nil).

      Lemma group_sum_collect_type e : ~ In g kl -> forall Γ τ {pf'},
          lookup equiv_dec Γ t
          = Some (Rec Closed group_sum_old_fields pf') ->
          nnrc_type τc Γ e τ ->
          forall r f,
            In (r, f) (group_sum_collect t g e) ->
            group_sum_typed row_type (r, f).
      Proof.
        intros ng.
        assert (eqg:tdot group_sum_old_fields g = Some (Coll row_type))
          by apply edot_fresh_concat_right_single.
        induction e; intros Γ τ pf' look ty r f inn.
        - destruct inn.
        - destruct inn.
        - destruct inn.
        - cbn [group_sum_collect group_sum_match] in inn.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
          apply in_app_or in inn; destruct inn as [inn|inn]; eauto.
        - cbn [group_sum_collect] in inn.
          destruct (group_sum_match t g (NNRCUnop u e)) as [[r' f']| ] eqn:ism.
          + destruct inn as [eqq|[]]; inversion eqq; subst r' f'.
            apply group_sum_match_inv in ism.
            destruct ism as [eqe closed].
            rewrite eqe in ty.
            eapply group_sum_match_type; eauto.
          + unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
            eauto.
        - cbn [group_sum_collect group_sum_match] in inn.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
          apply in_app_or in inn; destruct inn as [inn|inn]; eauto.
          destruct (string_dec v t); [destruct inn| ].
          eapply IHe2; [ |eassumption|exact inn].
          simpl; destruct (equiv_dec t v); [congruence|exact look].
        - cbn [group_sum_collect group_sum_match] in inn.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
          apply in_app_or in inn; destruct inn as [inn|inn]; eauto.
          destruct (string_dec v t); [destruct inn| ].
          eapply IHe2; [ |eassumption|exact inn].
          simpl; destruct (equiv_dec t v); [congruence|exact look].
        - cbn [group_sum_collect group_sum_match] in inn.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
          apply in_app_or in inn; destruct inn as [inn|inn]; eauto.
          apply in_app_or in inn; destruct inn as [inn|inn]; eauto.
        - cbn [group_sum_collect group_sum_match] in inn.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
          apply in_app_or in inn; destruct inn as [inn|inn]; eauto.
          apply in_app_or in inn; destruct inn as [inn|inn].
          + destruct (string_dec v t); [destruct inn| ].
            eapply IHe2; [ |eassumption|exact inn].
            simpl; destruct (equiv_dec t v); [congruence|exact look].
          + destruct (string_dec v0 t); [destruct inn| ].
            eapply IHe3; [ |eassumption|exact inn].
            simpl; destruct (equiv_dec t v0); [congruence|exact look].
        - cbn [group_sum_collect group_sum_match] in inn.
          apply type_NNRCGroupBy_inv in ty.
          destruct ty as [k0 [τl0 [pf0 [? [subl ty]]]]].
          eauto.
      Qed.

      Context (cn:string) (naggs:list (string * (var * nnrc))).

      (* the fields of the type of a group of the grouping operator *)
      Definition group_sum_new_fields : list (string*rtype) :=
        rec_concat_sort
          (rec_concat_sort (rproject τl kl)
                           (map (fun na => (fst na, Nat)) naggs))
          ((cn, Nat)::nil).

      Hypothesis g_nkl : ~ In g kl.
      Hypothesis cn_nkl : ~ In cn kl.
      Hypothesis kl_nnaggs : forall x, In x kl -> ~ In x (map fst naggs).
      Hypothesis cn_nnaggs : ~ In cn (map fst naggs).

      Lemma group_sum_new_fields_sorted :
        is_list_sorted ODT_lt_dec (domain group_sum_new_fields) = true.
      Proof.
        eapply rec_concat_sort_sorted; reflexivity.
      Qed.

      (* two type environments that only differ on the group *)
      Definition group_sum_tenvs (Γ Γ':tbindings) : Prop :=
        (exists pf1,
            lookup equiv_dec Γ t
            = Some (Rec Closed group_sum_old_fields pf1))
        /\ (exists pf2,
               lookup equiv_dec Γ' t
               = Some (Rec Closed group_sum_new_fields pf2))
        /\ (forall x, x <> t ->
                      lookup equiv_dec Γ x = lookup equiv_dec Γ' x).

      Lemma group_sum_tenvs_cons Γ Γ' x τ :
        x <> t ->
        group_sum_tenvs Γ Γ' ->
        group_sum_tenvs ((x,τ)::Γ) ((x,τ)::Γ').
      Proof.
        intros neq [look [look' others]].
        unfold group_sum_tenvs; simpl.
        match goal with
        | |- context [if ?c then _ else _] =>
          destruct c as [e|_]; [red in e; congruence| ]
        end.
        split; [exact look| ].
        split; [exact look'| ].
        intros y neqy.
        match goal with
        | |- context [if ?c then _ else _] => destruct c; auto
        end.
      Qed.

      (* reading a field of the new group *)
      Lemma group_sum_type_dot Γ Γ' n τ :
        group_sum_tenvs Γ Γ' ->
        tdot group_sum_new_fields n = Some τ ->
        nnrc_core_type τc Γ' (NNRCUnop (OpDot n) (NNRCVar t)) τ.
      Proof.
        intros [_ [[pf2 look'] _]] eqn.
        econstructor; [ |econstructor; exact look'].
        econstructor; exact eqn.
      Qed.

      (* a field of the old group, in a typed expression *)
      Lemma group_sum_type_dot_inv Γ Γ' n τ :
        group_sum_tenvs Γ Γ' ->
        nnrc_core_type τc Γ (NNRCUnop (OpDot n) (NNRCVar t)) τ ->
        tdot group_sum_old_fields n = Some τ.
      Proof.
        intros [[pf1 look] _] ty.
        invcs ty.
        match goal with [H:unary_op_type (OpDot n) _ _ |- _] => invcs H end.
        match goal with
        | [H:nnrc_core_type _ _ (NNRCVar t) _ |- _] => invcs H
        end.
        unfold var in *.
        match goal with
        | [H1:lookup equiv_dec Γ t = Some ?x,
           H2:lookup equiv_dec Γ t = Some ?y |- _] =>
          rewrite H1 in H2; invcs H2
        end.
        rtype_equalizer; subst.
        assumption.
      Qed.

      Lemma group_sum_body_type e : forall e' Γ Γ' τ,
          group_sum_body t g cn kl naggs e = Some e' ->
          group_sum_tenvs Γ Γ' ->
          nnrc_type τc Γ e τ ->
          nnrc_type τc Γ' e' τ.
      Proof.
        induction e; intros e' Γ Γ' τ eqb envs ty.
        - cbn in eqb; inversion eqb; subst.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor; eassumption.
        - cbn in eqb.
          destruct (string_dec v t); inversion eqb; subst.
          destruct envs as [_ [_ others]].
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor.
          unfold var in *.
          rewrite <- others; trivial.
        - cbn in eqb; inversion eqb; subst.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor; eassumption.
        - cbn in eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          cbn in eqb; inversion eqb; subst.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor; [eassumption|eapply IHe1; eauto|eapply IHe2; eauto].
        - cbn [group_sum_body] in eqb.
          destruct (group_sum_match t g (NNRCUnop u e)) as [[r f]| ] eqn:ism.
          + (* a sum *)
            apply group_sum_match_inv in ism.
            destruct ism as [eqe closed].
            rewrite eqe in ty.
            apply some_lift in eqb; destruct eqb as [n eqn ?]; subst e'.
            apply group_sum_field_In in eqn.
            assert (τ = Nat).
            { unfold nnrc_type in ty; cbn [nnrc_to_nnrc_base] in ty.
              invcs ty.
              match goal with
              | [H:unary_op_type OpNatSum _ _ |- _] => invcs H
              end.
              reflexivity. }
            subst τ.
            unfold nnrc_type; cbn [nnrc_to_nnrc_base].
            eapply group_sum_type_dot; [eassumption| ].
            apply group_sum_new_field.
            * intros ?; subst n.
              apply cn_nnaggs.
              apply (in_map fst) in eqn; exact eqn.
            * eapply group_sum_edot_const; eassumption.
          + destruct (group_count_match t g (NNRCUnop u e)) eqn:isc.
            * (* the count *)
              apply group_count_match_inv in isc.
              rewrite isc in ty.
              inversion eqb; subst e'.
              assert (τ = Nat).
              { unfold nnrc_type in ty; cbn [nnrc_to_nnrc_base] in ty.
                invcs ty.
                match goal with
                | [H:unary_op_type OpCount _ _ |- _] => invcs H
                end.
                reflexivity. }
              subst τ.
              unfold nnrc_type; cbn [nnrc_to_nnrc_base].
              eapply group_sum_type_dot; [eassumption| ].
              apply group_sum_new_count.
            * destruct (group_sum_read t u e) as [n| ] eqn:isr.
              -- (* a key *)
                destruct (in_dec string_dec n kl) as [ink| ];
                  inversion eqb; subst e'.
                apply group_sum_read_inv in isr.
                destruct isr as [? ?]; subst u e.
                unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *.
                eapply group_sum_type_dot; [eassumption| ].
                eapply group_sum_type_dot_inv in ty; [ |eassumption].
                unfold group_sum_old_fields, group_sum_new_fields, tdot in *.
                rewrite (group_sum_old_key _ kl) in ty by trivial.
                rewrite (group_sum_new_key _ _ kl); trivial.
                intros x inx.
                unfold domain; rewrite map_map; simpl.
                apply kl_nnaggs; trivial.
              -- apply some_lift in eqb; destruct eqb as [e1' eq1 ?]; subst e'.
                 unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
                 econstructor; [eassumption|eapply IHe; eauto].
        - cbn in eqb.
          destruct (string_dec v t); try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          cbn in eqb; inversion eqb; subst.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor; [eapply IHe1; eauto|eapply IHe2; eauto].
          apply group_sum_tenvs_cons; trivial.
        - cbn in eqb.
          destruct (string_dec v t); try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          cbn in eqb; inversion eqb; subst.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor; [eapply IHe1; eauto|eapply IHe2; eauto].
          apply group_sum_tenvs_cons; trivial.
        - cbn in eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e3) as [e3'| ];
            try discriminate eqb.
          inversion eqb; subst.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor; [eapply IHe1; eauto|eapply IHe2; eauto
                         |eapply IHe3; eauto].
        - cbn in eqb.
          destruct (string_dec v t); try discriminate eqb.
          destruct (string_dec v0 t); try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e1) as [e1'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e2) as [e2'| ];
            try discriminate eqb.
          destruct (group_sum_body t g cn kl naggs e3) as [e3'| ];
            try discriminate eqb.
          inversion eqb; subst.
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *; invcs ty.
          econstructor; [eapply IHe1; eauto|eapply IHe2; eauto
                         |eapply IHe3; eauto];
            apply group_sum_tenvs_cons; trivial.
        - cbn in eqb.
          apply some_lift in eqb; destruct eqb as [e1' eq1 ?]; subst e'.
          apply type_NNRCGroupBy_inv in ty.
          destruct ty as [k0 [τl0 [pf0 [? [subl ty]]]]]; subst τ.
          apply type_NNRCGroupBy; trivial.
          eapply IHe; eauto.
      Qed.

    End types.

  End typing.

End NNRCGroupSum.
