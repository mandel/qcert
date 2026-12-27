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

(** A grouping followed by sums is replaced by the grouped-sum operator:

    for t in groupby[g; ks](s) do
      ... natsum(flatten(for r in t.g do f)) ... count(t.g) ... t.k ...
    ~>
    for t in groupsum[count$; ks; sum$0...]
               (for t in s do ... + ([sum$0: let r = t in natsum(f)]
                                     + ([k2: t.k2] + [k1: t.k1]))) do
      ... t.sum$0 ... t.count$ ... t.k ...

    where [f] has no other free variable than [r], [k] is a key, and [t] is
    not used otherwise.  The body only needs, for each group, its keys, the
    sums and the number of rows.  The rewrite evaluates every sum on every
    row, which only preserves the semantics of well typed expressions. *)

Require Import String.
Require Import List.
Require Import Permutation.
Require Import Bool.
Require Import BinInt.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import TNNRCEq.
Require Import OptimizerStep.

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

    (** The keys of a row, read field by field.  Each new field is
        concatenated on the left. *)
    Definition group_sum_key_item (t:var) (k:string) : nnrc :=
      NNRCUnop (OpRec k) (NNRCUnop (OpDot k) (NNRCVar t)).

    Definition group_sum_keys (t:var) (kl:list string) : nnrc :=
      match kl with
      | nil => NNRCConst (drec nil)
      | k :: kl' =>
        fold_left
          (fun acc k' =>
             NNRCBinop OpRecConcat (group_sum_key_item t k') acc)
          kl' (group_sum_key_item t k)
      end.

    (** One row for the grouping operator: the keys of the row, and for each
        sum its value on that row *)
    Definition group_sum_row
               (t:var) (kl:list string)
               (naggs:list (string * (var * nnrc))) : nnrc :=
      fold_left
        (fun acc na =>
           NNRCBinop
             OpRecConcat
             (NNRCUnop (OpRec (fst na))
                       (NNRCLet (fst (snd na)) (NNRCVar t)
                                (NNRCUnop OpNatSum (snd (snd na)))))
             acc)
        naggs (group_sum_keys t kl).

    Definition group_sum_names (n:nat) : list string :=
      map (fun i => append "sum$" (nat_to_string10 i)) (seq 0 n).

    Definition group_sum_count_name : string := "count$".

    (** The names of the new fields are distinct and are not keys, and the
        partition field is not a key *)
    Definition group_sum_names_ok
               (g:string) (kl names:list string) : bool :=
      (if NoDup_dec names then true else false)
      && forallb (fun n => if in_dec string_dec n kl then false else true) names
      && (if in_dec string_dec g kl then false else true).

    (** *** The rewrite *)
    Definition tgroup_sum_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCFor t (NNRCGroupBy g kl s) body =>
        let aggs := nodup group_sum_agg_dec (group_sum_collect t g body) in
        let names := group_sum_names (List.length aggs) in
        let naggs := combine names aggs in
        let cn := group_sum_count_name in
        if group_sum_names_ok g kl (cn :: names) then
          match group_sum_body t g cn kl naggs body with
          | Some body' =>
            NNRCFor t
                    (NNRCUnop (OpGroupSum cn kl names)
                              (NNRCFor t s (group_sum_row t kl naggs)))
                    body'
          | None => e
          end
        else e
      | _ => e
      end.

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

    Lemma group_sum_names_ok_inv g kl cn names :
      group_sum_names_ok g kl (cn :: names) = true ->
      NoDup names
      /\ ~ In cn names
      /\ (forall x, In x kl -> ~ In x names)
      /\ ~ In cn kl
      /\ ~ In g kl.
    Proof.
      unfold group_sum_names_ok; intros eqq.
      apply Bool.andb_true_iff in eqq; destruct eqq as [eqq ng].
      apply Bool.andb_true_iff in eqq; destruct eqq as [nd nkl].
      destruct (NoDup_dec (cn :: names)) as [nd'| ]; [ |discriminate nd].
      inversion nd'; subst.
      rewrite forallb_forall in nkl.
      assert (nin:forall n, In n (cn::names) -> ~ In n kl).
      { intros n inn.
        specialize (nkl n inn).
        destruct (in_dec string_dec n kl); [discriminate nkl|assumption]. }
      repeat split; trivial.
      - intros x inx inn.
        apply (nin x); simpl; auto.
      - apply nin; simpl; auto.
      - destruct (in_dec string_dec g kl); [discriminate ng|assumption].
    Qed.

    Lemma group_sum_collect_closed t g e : forall r f,
        In (r, f) (group_sum_collect t g e) ->
        forall x, In x (nnrc_free_vars f) -> x = r.
    Proof.
      induction e; intros r f inn; cbn [group_sum_collect] in inn;
        match type of inn with
        | context [group_sum_match t g ?x] =>
          destruct (group_sum_match t g x) as [[r' f']| ] eqn:ism
        end;
        try (destruct inn as [eqq|inn]; [ |contradiction inn];
             inversion eqq; subst r' f';
             apply group_sum_match_inv in ism; apply ism);
        repeat match goal with
               | [H:In _ (_ ++ _) |- _] =>
                 apply in_app_or in H; destruct H as [H|H]
               | [H:In _ (if ?c then _ else _) |- _] =>
                 destruct c; [contradiction H| ]
               end;
        try contradiction;
        eauto.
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

  (* a field of a record built from a list without duplicates *)
  Lemma group_sum_edot_map {A B} (F:A -> B) (l:list (string*A)) n a :
    NoDup (map fst l) ->
    In (n,a) l ->
    edot (map (fun x => (fst x, F (snd x))) l) n = Some (F a).
  Proof.
    unfold edot.
    induction l as [|[m c] l IHl]; cbn [map fst snd assoc_lookupr In];
      [tauto| ].
    intros nd inn.
    inversion nd; subst.
    destruct inn as [eqq|inn].
    - inversion eqq; subst.
      destruct (assoc_lookupr
                  ODT_eqdec
                  (map (fun x => (fst x, F (snd x))) l) n) eqn:eqw.
      + apply assoc_lookupr_in in eqw.
        apply in_map_iff in eqw.
        destruct eqw as [[m c] [eqx inx]]; inversion eqx; subst.
        elim H1.
        apply (in_map fst) in inx; exact inx.
      + destruct (ODT_eqdec n n); [reflexivity|congruence].
    - rewrite IHl; trivial.
  Qed.

  (* adding new fields one by one, each on the left *)
  Lemma group_sum_fold_concat {A B} (f:B -> string*A) l : forall acc,
    is_list_sorted ODT_lt_dec (domain acc) = true ->
    NoDup (domain acc ++ domain (map f l)) ->
    fold_left (fun a x => rec_concat_sort (f x :: nil) a) l acc
    = rec_concat_sort acc (map f l).
  Proof.
    induction l as [|x l IHl]; cbn [fold_left map]; intros acc sorted nd.
    - rewrite rec_concat_sort_nil_r, sort_sorted_is_id; trivial.
    - change (domain (f x :: map f l))
        with (fst (f x) :: domain (map f l)) in nd.
      assert (nd':NoDup (fst (f x) :: domain acc ++ domain (map f l))).
      { eapply Permutation_NoDup; [ |exact nd].
        symmetry; apply Permutation_middle. }
      inversion nd' as [|? ? nin ndr]; subst.
      assert (ndx:NoDup (domain (acc ++ (f x :: nil)))).
      { rewrite domain_app.
        eapply Permutation_NoDup; [apply Permutation_app_comm| ].
        constructor.
        - intros inn; apply nin; apply in_or_app; auto.
        - eapply NoDup_app_inv; exact ndr. }
      rewrite (drec_concat_sort_app_comm (f x :: nil) acc).
      + rewrite IHl.
        * unfold rec_concat_sort.
          rewrite rec_sort_rec_sort_app1, <- app_assoc.
          reflexivity.
        * eapply rec_concat_sort_sorted; reflexivity.
        * eapply Permutation_NoDup; [ |exact nd].
          change (fst (f x) :: domain (map f l))
            with (((fst (f x))::nil) ++ domain (map f l)).
          rewrite app_assoc.
          apply Permutation_app_tail.
          change ((fst (f x))::nil) with (domain (f x :: nil)).
          rewrite <- domain_app.
          apply dom_perm.
          apply rec_sort_perm; trivial.
      + constructor; [ |eapply NoDup_app_inv; exact ndr].
        intros inn; apply nin; apply in_or_app; auto.
  Qed.

  (* projecting a record on some of its fields *)
  Lemma group_sum_rproject_fields {A} (F:string -> A) (r:list (string*A)) :
    forall kl,
      NoDup (domain r) ->
      sublist kl (domain r) ->
      (forall k, In k kl -> edot r k = Some (F k)) ->
      rproject r kl = map (fun k => (k, F k)) kl.
  Proof.
    induction r as [|[a v] r IHr]; intros kl nd subl look.
    - inversion subl; subst; reflexivity.
    - cbn [domain map fst] in nd, subl.
      inversion nd as [|? ? nin ndr]; subst.
      (* a field is read in the tail first *)
      assert (cons:forall k,
                 edot ((a,v)::r) k
                 = match edot r k with
                   | Some w => Some w
                   | None => edot ((a,v)::nil) k
                   end)
        by (intros; apply (assoc_lookupr_app ((a,v)::nil) r)).
      assert (tail:forall kl',
                 sublist kl' (domain r) ->
                 (forall k, In k kl' -> In k kl) ->
                 rproject r kl' = map (fun k => (k, F k)) kl').
      { intros kl' subl' inn.
        apply IHr; trivial.
        intros k ink.
        specialize (look k (inn _ ink)).
        rewrite cons in look.
        destruct (edot r k) eqn:eqr; [exact look| ].
        assert (inr:In k (domain r)) by (eapply sublist_In; eauto).
        destruct (in_dom_lookupr r k ODT_eqdec inr) as [w eqw].
        assert (some:edot r k = Some w) by exact eqw.
        congruence. }
      unfold rproject; cbn [filter fst]; fold (rproject r kl).
      inversion subl; subst.
      + assert (eqa:F a = v).
        { specialize (look a (or_introl eq_refl)).
          rewrite cons, (group_sum_edot_nin r a nin) in look.
          unfold edot in look; cbn [assoc_lookupr] in look.
          destruct (ODT_eqdec a a) as [_|bad]; [ |elim bad; reflexivity].
          congruence. }
        destruct (in_dec string_dec a (a :: l1)) as [_|bad];
          [ |elim bad; simpl; auto].
        cbn [map]; rewrite eqa; f_equal.
        assert (skip:rproject r (a :: l1) = rproject r l1).
        { unfold rproject.
          apply filter_ext_in; intros [b w] inb; cbn [fst].
          assert (a <> b)
            by (intros ?; subst; apply nin; apply (in_map fst) in inb;
                exact inb).
          destruct (in_dec string_dec b (a :: l1)) as [i|ni];
            destruct (in_dec string_dec b l1) as [i'|ni']; trivial.
          - destruct i; [congruence|contradiction].
          - elim ni; simpl; auto. }
        rewrite skip.
        apply tail; [assumption|intros; simpl; auto].
      + destruct (in_dec string_dec a kl) as [ina| ].
        * elim nin; eapply sublist_In; eauto.
        * apply tail; auto.
  Qed.

  (* the keys of a record, added one by one *)
  Lemma group_sum_fold_keys {A} (F:string -> A) (r:list (string*A)) k kl :
    is_list_sorted ODT_lt_dec (domain r) = true ->
    sublist (k :: kl) (domain r) ->
    (forall x, In x (k :: kl) -> edot r x = Some (F x)) ->
    fold_left (fun a x => rec_concat_sort ((x, F x)::nil) a) kl ((k, F k)::nil)
    = rproject r (k :: kl).
  Proof.
    intros sorted subl look.
    assert (nd:NoDup (domain r))
      by (apply is_list_sorted_NoDup_strlt; exact sorted).
    assert (eqd:domain (map (fun x => (x, F x)) kl) = kl).
    { unfold domain; rewrite map_map; simpl; apply map_id. }
    rewrite (group_sum_fold_concat (fun x => (x, F x))).
    - unfold rec_concat_sort.
      change (((k, F k) :: nil) ++ map (fun x => (x, F x)) kl)
        with (map (fun x => (x, F x)) (k :: kl)).
      rewrite <- (group_sum_rproject_fields F r (k :: kl) nd subl look).
      apply sort_sorted_is_id.
      eapply is_list_sorted_sublist; [exact sorted| ].
      apply sublist_domain.
      apply sublist_rproject.
    - reflexivity.
    - rewrite eqd.
      change (domain ((k, F k) :: nil) ++ kl) with (k :: kl).
      eapply sublist_NoDup; eauto.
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

  (** ** The groups of a grouping *)
  Section groups.
    Context {fruntime:foreign_runtime}.

    Lemma group_sum_lift_map_In {A B} (f:A -> option B) l l' y :
      lift_map f l = Some l' ->
      In y l' ->
      exists x, In x l /\ f x = Some y.
    Proof.
      revert l'.
      induction l as [|a l IHl]; simpl; intros l' eqq inn.
      - inversion eqq; subst; destruct inn.
      - destruct (f a) as [b| ] eqn:eqa; try discriminate eqq.
        apply some_lift in eqq; destruct eqq as [r eqr ?]; subst l'.
        destruct inn as [?|inn].
        + subst b; eauto.
        + destruct (IHl _ eqr inn) as [x [? ?]]; eauto.
    Qed.

    Lemma group_sum_lift_filter_incl {A} (f:A -> option bool) l l' :
      lift_filter f l = Some l' ->
      forall x, In x l' -> In x l.
    Proof.
      revert l'.
      induction l as [|a l IHl]; simpl; intros l' eqq x inx.
      - inversion eqq; subst; destruct inx.
      - destruct (f a) as [b| ]; try discriminate eqq.
        destruct (lift_filter f l) as [r| ]; try discriminate eqq.
        assert (l' = if b then a::r else r) by (destruct b; congruence).
        subst l'; clear eqq.
        destruct b; [destruct inx; auto| ].
        + right; eapply IHl; eauto.
        + right; eapply IHl; eauto.
    Qed.

    (* a group has the key of a row, and its rows are rows of the input *)
    Lemma group_sum_groups (key:data -> option data) l gs :
      group_by_nested_eval key l = Some gs ->
      forall kg,
        In kg gs ->
        (exists d, In d l /\ key d = Some (fst kg)) /\ incl (snd kg) l.
    Proof.
      unfold group_by_nested_eval.
      intros eqq kg inkg.
      apply some_olift in eqq; destruct eqq as [keys eqkeys eqgs].
      symmetry in eqgs.
      apply some_lift in eqkeys; destruct eqkeys as [dupkeys eqdup ?];
        subst keys.
      destruct (group_sum_lift_map_In _ _ _ _ eqgs inkg) as [k [ink eqg]].
      apply some_olift in eqg; destruct eqg as [rows eqrows eqp].
      inversion eqp; subst kg; clear eqp; cbn [fst snd].
      split.
      - assert (ink':In k dupkeys)
          by (eapply sublist_In; [apply bdistinct_sublist|exact ink]).
        destruct (group_sum_lift_map_In _ _ _ _ eqdup ink') as [d [? ?]]; eauto.
      - intros x inx.
        unfold group_of_key in eqrows.
        eapply group_sum_lift_filter_incl; eauto.
    Qed.

    (* the two loops over the two lists of groups *)
    Lemma group_sum_loop {A} (f:A -> option data) (f':A -> option data)
          (mp:A -> A) (F F':data -> option data) l :
      (forall x,
          In x l ->
          exists a b, f x = Some a /\ f' (mp x) = Some b /\ F a = F' b) ->
      exists la lb,
        lift_map f l = Some la
        /\ lift_map f' (map mp l) = Some lb
        /\ lift_map F la = lift_map F' lb.
    Proof.
      induction l as [|x l IHl]; simpl; intros ok.
      - exists nil, nil; auto.
      - destruct (ok x) as [a [b [eqa [eqb eqF]]]]; [auto| ].
        destruct IHl as [la [lb [eqla [eqlb eql]]]]; [auto| ].
        rewrite eqa, eqb, eqla, eqlb.
        exists (a::la), (b::lb); simpl.
        rewrite eqF, eql; auto.
    Qed.

  End groups.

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

  (** ** Correctness *)
  Section correctness.
    Context {m:basic_model}.

    (* the expression that computes one field of a row *)
    Definition group_sum_item (t:var) (na:string * (var * nnrc)) : nnrc :=
      NNRCUnop (OpRec (fst na))
               (NNRCLet (fst (snd na)) (NNRCVar t)
                        (NNRCUnop OpNatSum (snd (snd na)))).

    Section rows.
      Context (τc:tbindings) (t:var) (kl:list string).
      Context {k:record_kind} {τl:list (string*rtype)}
              {pf:is_list_sorted ODT_lt_dec (domain τl) = true}.
      Context (naggs:list (string * (var * nnrc))).

      Local Notation row_type := (Rec k τl pf).

      Hypothesis naggs_ok :
        forall n a,
          In (n,a) naggs ->
          (forall x, In x (nnrc_free_vars (snd a)) -> x = fst a)
          /\ group_sum_typed τc row_type a.

      Lemma group_sum_item_type Γ n a :
        lookup equiv_dec Γ t = Some row_type ->
        In (n,a) naggs ->
        forall pfn,
          nnrc_type τc Γ (group_sum_item t (n,a))
                    (Rec Closed ((n,Nat)::nil) pfn).
      Proof.
        intros look inn pfn.
        destruct (naggs_ok _ _ inn) as [closed ty].
        unfold group_sum_item, nnrc_type; cbn [nnrc_to_nnrc_base fst snd].
        econstructor; [apply type_OpRec| ].
        econstructor; [econstructor; exact look| ].
        econstructor; [econstructor| ].
        unfold group_sum_typed, nnrc_type in ty.
        change ((fst a, row_type) :: Γ)
          with (((fst a, row_type)::nil) ++ Γ).
        rewrite <- (app_nil_r Γ).
        apply (nnrc_core_type_remove_almost_disjoint_env
                 ((fst a, row_type)::nil) Γ nil).
        - intros x _ inx.
          rewrite <- nnrc_to_nnrc_base_free_vars_same in inx.
          apply closed in inx; subst; simpl; auto.
        - exact ty.
      Qed.

      (* adding fields one by one, on the left of a typed record *)
      Lemma group_sum_row_fold_type {B} (item:B -> nnrc) (fld:B -> string*rtype)
            Γ (l:list B) :
        (forall x,
            In x l ->
            forall pfx,
              nnrc_type τc Γ (item x) (Rec Closed (fld x :: nil) pfx)) ->
        forall e acc sorted,
          nnrc_type τc Γ e (Rec Closed acc sorted) ->
          exists pf',
            nnrc_type
              τc Γ
              (fold_left (fun a x => NNRCBinop OpRecConcat (item x) a) l e)
              (Rec Closed
                   (fold_left (fun a x => rec_concat_sort (fld x :: nil) a)
                              l acc) pf').
      Proof.
        induction l as [|x l IHl];
          intros items e acc sorted tye; cbn [fold_left].
        - exists sorted; exact tye.
        - assert (pfx:is_list_sorted
                        ODT_lt_dec (domain (fld x :: nil)) = true)
            by (destruct (fld x); reflexivity).
          assert (tyi:=items x (or_introl eq_refl) pfx).
          apply (IHl (fun y iny => items y (or_intror iny))
                     _ _ (rec_concat_sort_sorted (fld x :: nil) acc _ eq_refl)).
          unfold nnrc_type in *; cbn [nnrc_to_nnrc_base] in *.
          econstructor; [ |exact tyi|exact tye].
          econstructor; reflexivity.
      Qed.

      (* the keys of a typed row *)
      Lemma group_sum_keys_type Γ :
        lookup equiv_dec Γ t = Some row_type ->
        sublist kl (domain τl) ->
        exists pf',
          nnrc_type τc Γ (group_sum_keys t kl)
                    (Rec Closed (rproject τl kl) pf').
      Proof.
        intros look subl.
        assert (projsorted:
                  is_list_sorted ODT_lt_dec (domain (rproject τl kl)) = true).
        { apply (is_list_sorted_sublist pf).
          apply sublist_domain.
          apply sublist_rproject. }
        set (F := fun x => match edot τl x with
                           | Some τx => τx
                           | None => Nat
                           end).
        assert (reads:forall x, In x kl -> edot τl x = Some (F x)).
        { intros x inx.
          assert (inτ:In x (domain τl)) by (eapply sublist_In; eauto).
          destruct (in_dom_lookupr τl x ODT_eqdec inτ) as [τx eqx].
          assert (some:edot τl x = Some τx) by exact eqx.
          unfold F; rewrite some; reflexivity. }
        assert (items:
                  forall x,
                    In x kl ->
                    forall pfx,
                      nnrc_type τc Γ (group_sum_key_item t x)
                                (Rec Closed ((x, F x)::nil) pfx)).
        { intros x inx pfx.
          unfold group_sum_key_item, nnrc_type; cbn [nnrc_to_nnrc_base].
          econstructor; [apply type_OpRec| ].
          econstructor; [econstructor; apply reads; exact inx| ].
          econstructor; exact look. }
        destruct kl as [|x kl'].
        - assert (eqp:rproject τl nil = nil).
          { clear; induction τl as [|a l IHl]; [reflexivity|exact IHl]. }
          revert projsorted; rewrite eqp; intros projsorted.
          exists projsorted.
          unfold group_sum_keys, nnrc_type; cbn [nnrc_to_nnrc_base].
          econstructor.
          apply dtrec_full; constructor.
        - assert (firstsorted:
                    is_list_sorted ODT_lt_dec (domain ((x, F x)::nil)) = true)
            by reflexivity.
          rewrite <- (group_sum_fold_keys F τl x kl' pf subl reads)
            in projsorted |- *.
          destruct (group_sum_row_fold_type
                      (group_sum_key_item t) (fun y => (y, F y)) Γ kl'
                      (fun y iny => items y (or_intror iny))
                      _ _ firstsorted (items x (or_introl eq_refl) firstsorted))
            as [pf' ty].
          exists pf'; exact ty.
      Qed.

      (* the keys and the sums of a row are distinct fields *)
      Lemma group_sum_row_nodup {A} (r:list (string*A)) :
        is_list_sorted ODT_lt_dec (domain r) = true ->
        NoDup (map fst naggs) ->
        (forall x, In x kl -> ~ In x (map fst naggs)) ->
        NoDup (domain (rproject r kl) ++ map fst naggs).
      Proof.
        intros sorted nd disj.
        apply NoDup_app; trivial.
        - intros x inx.
          apply rproject_domain_in in inx.
          apply disj; tauto.
        - apply is_list_sorted_NoDup_strlt.
          eapply is_list_sorted_sublist; [exact sorted| ].
          apply sublist_domain.
          apply sublist_rproject.
      Qed.

      Lemma group_sum_row_type Γ :
        lookup equiv_dec Γ t = Some row_type ->
        sublist kl (domain τl) ->
        NoDup (map fst naggs) ->
        (forall x, In x kl -> ~ In x (map fst naggs)) ->
        exists pf',
          nnrc_type τc Γ (group_sum_row t kl naggs)
                    (Rec Closed
                         (rec_concat_sort
                            (rproject τl kl)
                            (map (fun na => (fst na, Nat)) naggs)) pf').
      Proof.
        intros look subl nd disj.
        destruct (group_sum_keys_type Γ look subl) as [projsorted tykeys].
        assert (nodup:
                  NoDup (domain (rproject τl kl)
                                ++ domain (map (fun na:string * (var * nnrc) =>
                                                  (fst na, Nat)) naggs))).
        { unfold domain at 2; rewrite map_map; cbn [fst].
          apply group_sum_row_nodup; trivial. }
        rewrite <- (group_sum_fold_concat
                      (fun na:string * (var * nnrc) => (fst na, Nat))
                      naggs _ projsorted nodup).
        apply (group_sum_row_fold_type
                 (group_sum_item t) (fun na => (fst na, Nat)) Γ naggs)
          with (sorted := projsorted); [ |exact tykeys].
        intros [n a] inn pfx.
        apply group_sum_item_type; trivial.
      Qed.

      Context (cenv:bindings) (τenv:tbindings) (env:bindings).
      Hypothesis cenv_ok : bindings_type cenv τc.

      Local Notation cev env e :=
        (@nnrc_core_eval _ brand_relation_brands cenv env (nnrc_to_nnrc_base e)).

      (* the value of the sum [a] on a row (it is defined on typed rows) *)
      Definition group_sum_value (a:var * nnrc) (d:data) : Z :=
        match group_sum_row_value brand_relation_brands cenv a d with
        | Some z => z
        | None => 0%Z
        end.

      (* the row of the operator *)
      Definition group_sum_row_data (d:data) : data :=
        match d with
        | drec r =>
          drec (rec_concat_sort
                  (rproject r kl)
                  (map (fun na => (fst na, dnat (group_sum_value (snd na) d)))
                       naggs))
        | _ => d
        end.

      Lemma group_sum_row_value_typed n a d :
        In (n,a) naggs ->
        d ▹ row_type ->
        group_sum_row_value brand_relation_brands cenv a d
        = Some (group_sum_value a d).
      Proof.
        intros inn typ.
        destruct (naggs_ok _ _ inn) as [_ ty].
        assert (tysum:nnrc_type τc ((fst a, row_type)::nil)
                                (NNRCUnop OpNatSum (snd a)) Nat).
        { unfold group_sum_typed, nnrc_type in *; cbn [nnrc_to_nnrc_base].
          econstructor; [econstructor|exact ty]. }
        assert (bt:bindings_type ((fst a, d)::nil) ((fst a, row_type)::nil))
          by (repeat constructor; trivial).
        destruct (typed_nnrc_yields_typed_data
                    cenv _ _ _ cenv_ok bt tysum) as [x [eqx typx]].
        unfold nnrc_eval in eqx; cbn [nnrc_to_nnrc_base nnrc_core_eval] in eqx.
        unfold group_sum_value, group_sum_row_value.
        destruct (cev ((fst a, d)::nil) (snd a)) as [v| ];
          cbn [olift unary_op_eval] in eqx |- *; try discriminate eqx.
        apply some_lift in eqx; destruct eqx as [z eqz _].
        destruct v; try discriminate eqz.
        cbn [group_sum_bag lift_oncoll] in eqz |- *.
        rewrite eqz; reflexivity.
      Qed.

      (* adding fields one by one, on the left of a record *)
      Lemma group_sum_row_fold_eval {B} env0 (item:B -> nnrc)
            (fld:B -> string*data) (l:list B) :
        (forall x,
            In x l ->
            cev env0 (item x) = Some (drec (fld x :: nil))) ->
        forall e acc,
          cev env0 e = Some (drec acc) ->
          cev env0 (fold_left
                      (fun a x => NNRCBinop OpRecConcat (item x) a) l e)
          = Some (drec (fold_left
                          (fun a x => rec_concat_sort (fld x :: nil) a)
                          l acc)).
      Proof.
        induction l as [|x l IHl];
          intros items e acc eqe; cbn [fold_left].
        - exact eqe.
        - apply IHl; [intros; apply items; simpl; auto| ].
          assert (eqi:=items x (or_introl eq_refl)).
          cbn [nnrc_to_nnrc_base nnrc_core_eval].
          rewrite eqe, eqi.
          reflexivity.
      Qed.

      (* a typed row is a sorted record with the fields of its type *)
      Lemma group_sum_typed_record r :
        drec r ▹ row_type ->
        is_list_sorted ODT_lt_dec (domain r) = true
        /\ sublist (domain τl) (domain r).
      Proof.
        intros typ.
        split.
        - assert (dn:data_normalized brand_relation_brands (drec r))
            by (eapply data_type_normalized; eassumption).
          inversion dn; assumption.
        - invcs typ.
          rtype_equalizer; subst.
          match goal with
          | [F:Forall2 _ r ?rl, S:sublist τl ?rl |- _] =>
            assert (eqd:domain r = domain rl);
              [ |rewrite eqd; apply sublist_domain; exact S]
          end.
          match goal with
          | [F:Forall2 _ r _ |- _] => revert F
          end.
          clear; intros F.
          induction F as [|x y l l' xy F IH]; [reflexivity| ].
          destruct xy as [eqxy _]; simpl; rewrite eqxy, IH; reflexivity.
      Qed.

      Lemma group_sum_keys_eval r :
        drec r ▹ row_type ->
        sublist kl (domain τl) ->
        cev ((t, drec r)::env) (group_sum_keys t kl)
        = Some (drec (rproject r kl)).
      Proof.
        intros typ subl.
        destruct (group_sum_typed_record r typ) as [sorted subτ].
        assert (subr:sublist kl (domain r))
          by (etransitivity; eassumption).
        set (F := fun x => match edot r x with
                           | Some d => d
                           | None => dunit
                           end).
        assert (reads:forall x, In x kl -> edot r x = Some (F x)).
        { intros x inx.
          assert (inr:In x (domain r)) by (eapply sublist_In; eauto).
          destruct (in_dom_lookupr r x ODT_eqdec inr) as [d eqx].
          assert (some:edot r x = Some d) by exact eqx.
          unfold F; rewrite some; reflexivity. }
        assert (items:
                  forall x,
                    In x kl ->
                    cev ((t, drec r)::env) (group_sum_key_item t x)
                    = Some (drec ((x, F x)::nil))).
        { intros x inx.
          unfold group_sum_key_item;
            cbn [nnrc_to_nnrc_base nnrc_core_eval lookup].
          match goal with
          | |- context [if ?c then _ else _] =>
            destruct c as [_|bad]; [ |destruct bad; reflexivity]
          end.
          cbn [olift unary_op_eval].
          rewrite (reads x inx); reflexivity. }
        destruct kl as [|x kl'].
        - assert (eqp:rproject r nil = nil).
          { clear; induction r as [|a l IHl]; [reflexivity|exact IHl]. }
          rewrite eqp; reflexivity.
        - rewrite <- (group_sum_fold_keys F r x kl' sorted subr reads).
          exact (group_sum_row_fold_eval
                   ((t, drec r)::env) (group_sum_key_item t)
                   (fun y => (y, F y)) kl'
                   (fun y iny => items y (or_intror iny))
                   _ _ (items x (or_introl eq_refl))).
      Qed.

      Lemma group_sum_row_eval r :
        drec r ▹ row_type ->
        sublist kl (domain τl) ->
        NoDup (map fst naggs) ->
        (forall x, In x kl -> ~ In x (map fst naggs)) ->
        cev ((t, drec r)::env) (group_sum_row t kl naggs)
        = Some (group_sum_row_data (drec r)).
      Proof.
        intros typ subl nd disj.
        destruct (group_sum_typed_record r typ) as [sorted _].
        assert (projsorted:is_list_sorted ODT_lt_dec
                                          (domain (rproject r kl)) = true).
        { eapply is_list_sorted_sublist; [exact sorted| ].
          apply sublist_domain.
          apply sublist_rproject. }
        unfold group_sum_row_data.
        assert (nodup:
                  NoDup (domain (rproject r kl)
                                ++ domain
                                (map (fun na:string * (var * nnrc) =>
                                        (fst na,
                                         dnat (group_sum_value (snd na)
                                                               (drec r))))
                                     naggs))).
        { unfold domain at 2; rewrite map_map; cbn [fst].
          apply group_sum_row_nodup; trivial. }
        rewrite <- (group_sum_fold_concat
                      (fun na:string * (var * nnrc) =>
                         (fst na, dnat (group_sum_value (snd na) (drec r))))
                      naggs _ projsorted nodup).
        assert (items:
                  forall n a,
                    In (n,a) naggs ->
                    cev ((t, drec r)::env) (group_sum_item t (n,a))
                    = Some (drec
                              ((n, dnat (group_sum_value a (drec r)))::nil))).
        { intros n a inn.
          destruct (naggs_ok _ _ inn) as [closed _].
          assert (eqv:cev ((fst a, drec r)::(t, drec r)::env) (snd a)
                      = cev ((fst a, drec r)::nil) (snd a)).
          { apply nnrc_core_eval_equiv_free_in_env; intros x inx.
            rewrite <- nnrc_to_nnrc_base_free_vars_same in inx.
            apply closed in inx; subst x.
            simpl.
            match goal with
            | |- context [if ?c then _ else _] =>
              destruct c as [_|bad]; [reflexivity|destruct bad; reflexivity]
            end. }
          unfold group_sum_item; cbn [nnrc_to_nnrc_base nnrc_core_eval fst snd].
          cbn [lookup].
          match goal with
          | |- context [if ?c then _ else _] =>
            destruct c as [_|bad]; [ |destruct bad; reflexivity]
          end.
          cbn [olift].
          unfold var in *.
          rewrite eqv.
          assert (rv := group_sum_row_value_typed _ _ _ inn typ).
          unfold group_sum_row_value in rv.
          unfold var in *.
          match type of rv with
          | olift _ ?c = _ => destruct c as [v| ]; [ |discriminate rv]
          end.
          cbn [olift] in rv |- *.
          destruct v; try discriminate rv.
          cbn [group_sum_bag] in rv.
          cbn [unary_op_eval lift_oncoll].
          rewrite rv; reflexivity. }
        apply (group_sum_row_fold_eval
                 ((t, drec r)::env) (group_sum_item t)
                 (fun na => (fst na, dnat (group_sum_value (snd na) (drec r))))
                 naggs).
        - intros [n a] inn; apply items; exact inn.
        - apply group_sum_keys_eval; assumption.
      Qed.

      (* the column of a sum, on typed rows *)
      Lemma group_sum_column_typed n a rows :
        In (n,a) naggs ->
        Forall (fun d => d ▹ row_type) rows ->
        group_sum_column brand_relation_brands cenv a rows
        = Some (group_sum_Z (map (group_sum_value a) rows)).
      Proof.
        intros inn typ.
        unfold group_sum_column.
        replace (lift_map (group_sum_row_value brand_relation_brands cenv a) rows)
          with (Some (map (group_sum_value a) rows)); [reflexivity| ].
        induction typ as [|d rows typd typ IH]; [reflexivity| ].
        cbn [map lift_map].
        rewrite (group_sum_row_value_typed _ _ _ inn typd).
        rewrite <- IH; reflexivity.
      Qed.

      (* and the sums of the operator *)
      Lemma group_sum_fields_typed rows :
        NoDup (map fst naggs) ->
        Forall (fun d => d ▹ row_type) rows ->
        group_sum_fields (map fst naggs) (map group_sum_row_data rows)
        = Some (map (fun na =>
                       (fst na,
                        dnat (group_sum_Z
                                (map (group_sum_value (snd na)) rows))))
                    naggs).
      Proof.
        intros nd typ.
        assert (col:
                  forall n a,
                    In (n,a) naggs ->
                    lift_map (fun d => match d with
                                       | drec r => edot r n
                                       | _ => None
                                       end) (map group_sum_row_data rows)
                    = Some (map (fun d => dnat (group_sum_value a d)) rows)).
        { intros n a inn.
          induction typ as [|d rows typd typ IH]; [reflexivity| ].
          cbn [map lift_map].
          rewrite IH.
          assert (isr:exists r, d = drec r)
            by (destruct d; try solve [inversion typd]; eauto).
          destruct isr as [r ?]; subst d.
          cbn [group_sum_row_data].
          rewrite group_sum_edot_concat.
          rewrite (group_sum_edot_map
                     (fun a => dnat (group_sum_value a (drec r))) naggs n a)
            by trivial.
          reflexivity. }
        assert (sums:
                  forall a,
                    dsum (map (fun d => dnat (group_sum_value a d)) rows)
                    = Some (group_sum_Z (map (group_sum_value a) rows))).
        { intros a; clear.
          induction rows as [|d rows IH]; [reflexivity| ].
          cbn [map dsum].
          rewrite IH; reflexivity. }
        unfold group_sum_fields.
        assert (sub:forall n a, In (n,a) naggs -> In (n,a) naggs) by auto.
        revert sub.
        generalize naggs at 1 3 4.
        intros l; induction l as [|[n a] l IHl]; intros sub; [reflexivity| ].
        cbn [map lift_map fst snd].
        rewrite (col n a) by (apply sub; simpl; auto).
        cbn [olift].
        rewrite sums.
        cbn [lift].
        rewrite IHl by (intros; apply sub; simpl; auto).
        reflexivity.
      Qed.

    End rows.

    Lemma tgroup_sum_arrow t g kl s body cn naggs body' :
      (forall n a, In (n,a) naggs -> In a (group_sum_collect t g body)) ->
      NoDup (map fst naggs) ->
      ~ In cn (map fst naggs) ->
      (forall x, In x kl -> ~ In x (map fst naggs)) ->
      ~ In cn kl ->
      ~ In g kl ->
      group_sum_body t g cn kl naggs body = Some body' ->
      tnnrc_rewrites_to
        (NNRCFor t (NNRCGroupBy g kl s) body)
        (NNRCFor t
                 (NNRCUnop (OpGroupSum cn kl (map fst naggs))
                           (NNRCFor t s (group_sum_row t kl naggs)))
                 body').
    Proof.
      intros collected nd cn_nnaggs kl_nnaggs cn_nkl g_nkl eqbody
             τcenv τenv τout ty.
      unfold nnrc_type in ty; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
      match goal with
      | [H:nnrc_core_type _ _ (nnrc_group_by _ _ _) _ |- _] =>
        rename H into tyg
      end.
      match goal with
      | [H:nnrc_core_type _ _ (nnrc_to_nnrc_base body) _ |- _] =>
        rename H into tybody
      end.
      apply (type_NNRCGroupBy_inv τcenv τenv g kl s) in tyg.
      destruct tyg as [k [τl [pf [eqt [subl tys]]]]].
      unfold GroupBy_type in eqt.
      assert (eqr:τ₁ = Rec Closed
                            (@group_sum_old_fields m g kl k τl pf)
                            rec_sort_pf)
        by (apply rtype_fequal; inversion eqt; assumption).
      subst τ₁; clear eqt.
      assert (lookold:
                lookup equiv_dec
                       ((t, Rec Closed (@group_sum_old_fields m g kl k τl pf)
                                rec_sort_pf) :: τenv) t
                = Some (Rec Closed (@group_sum_old_fields m g kl k τl pf)
                            rec_sort_pf)).
      { cbn [lookup].
        destruct (equiv_dec t t) as [_|bad];
          [reflexivity|destruct bad; reflexivity]. }
      assert (naggs_ok:
                forall n a,
                  In (n,a) naggs ->
                  (forall x, In x (nnrc_free_vars (snd a)) -> x = fst a)
                  /\ group_sum_typed τcenv (Rec k τl pf) a).
      { intros n [r f] inn.
        apply collected in inn.
        split.
        - eapply group_sum_collect_closed; eauto.
        - eapply group_sum_collect_type;
            [exact g_nkl|exact lookold|exact tybody|exact inn]. }
      split.
      - (* types *)
        assert (lookrow:
                  lookup equiv_dec ((t, Rec k τl pf) :: τenv) t
                  = Some (Rec k τl pf)).
        { cbn [lookup].
          destruct (equiv_dec t t) as [_|bad];
            [reflexivity|destruct bad; reflexivity]. }
        destruct (group_sum_row_type τcenv t kl naggs naggs_ok _ lookrow subl
                                     nd kl_nnaggs)
          as [pfrow tyrow].
        assert (kl_sorted:is_list_sorted ODT_lt_dec kl = true)
          by (eapply is_list_sorted_sublist; [exact pf|exact subl]).
        assert (projsorted:
                  is_list_sorted ODT_lt_dec (domain (rproject τl kl)) = true).
        { apply (is_list_sorted_sublist pf).
          apply sublist_domain.
          apply sublist_rproject. }
        assert (subl':
                  sublist kl (domain (rec_concat_sort
                                        (rproject τl kl)
                                        (map (fun na => (fst na, Nat))
                                             naggs)))).
        { eapply Sorted_incl_sublist.
          - apply (proj1 (is_list_sorted_Sorted_iff ODT_lt_dec _)); exact kl_sorted.
          - apply (proj1 (is_list_sorted_Sorted_iff ODT_lt_dec _)); exact pfrow.
          - intros x inx.
            eapply sublist_In;
              [apply rec_concat_sort_sublist_sorted; exact projsorted| ].
            apply rproject_domain_in; split; trivial.
            eapply sublist_In; eauto. }
        assert (nats:
                  Forall (fun x =>
                            tdot (rec_concat_sort
                                    (rproject τl kl)
                                    (map (fun na => (fst na, Nat)) naggs)) x
                            = Some Nat) (map fst naggs)).
        { apply Forall_forall; intros n inn.
          apply in_map_iff in inn; destruct inn as [[n' a] [? inn]].
          simpl in *; subst n'.
          unfold tdot.
          rewrite group_sum_edot_concat.
          rewrite (group_sum_edot_const naggs Nat n a inn).
          reflexivity. }
        assert (eqnew:
                  rec_concat_sort
                    (rec_concat_sort
                       (rproject (rec_concat_sort
                                    (rproject τl kl)
                                    (map (fun na => (fst na, Nat)) naggs)) kl)
                       (map (fun x => (x, Nat)) (map fst naggs)))
                    ((cn, Nat)::nil)
                  = group_sum_new_fields kl cn naggs (τl:=τl)).
        { unfold group_sum_new_fields.
          rewrite group_sum_rproject_concat.
          - rewrite map_map; reflexivity.
          - exact pf.
          - intros x inx inkl.
            unfold domain in inx; rewrite map_map in inx; simpl in inx.
            eapply kl_nnaggs; eauto. }
        assert (pfnew:is_list_sorted
                        ODT_lt_dec
                        (domain (group_sum_new_fields kl cn naggs (τl:=τl)))
                      = true)
          by apply group_sum_new_fields_sorted.
        unfold nnrc_type; cbn [nnrc_to_nnrc_base].
        apply (@type_cNNRCFor
                 m τcenv (Rec Closed (group_sum_new_fields kl cn naggs) pfnew)).
        + eapply type_cNNRCUnop.
          * assert (opty:
                      unary_op_type
                        (OpGroupSum cn kl (map fst naggs))
                        (Coll (Rec Closed
                                   (rec_concat_sort
                                      (rproject τl kl)
                                      (map (fun na => (fst na, Nat)) naggs))
                                   pfrow))
                        (Coll (Rec Closed
                                   (group_sum_new_fields kl cn naggs) pfnew))).
            { clear tybody.
              revert pfnew.
              rewrite <- eqnew.
              intros pfnew.
              apply type_OpGroupSum; assumption. }
            exact opty.
          * econstructor; [exact tys|exact tyrow].
        + eapply (group_sum_body_type τcenv t g kl cn naggs
                                      g_nkl cn_nkl kl_nnaggs cn_nnaggs
                                      body body' _ _ _ eqbody);
            [ |exact tybody].
          split; [exists rec_sort_pf; exact lookold| ].
          split.
          * exists pfnew.
            cbn [lookup].
            match goal with
            | |- context [if ?c then _ else _] =>
              destruct c as [_|bad]; [reflexivity|destruct bad; reflexivity]
            end.
          * intros x neq; cbn [lookup].
            match goal with
            | |- context [if ?c then _ else _] =>
              destruct c as [e|_]; [red in e; congruence| ]
            end.
            reflexivity.
      - (* values *)
        intros cenv env cenv_ok env_ok.
        destruct (typed_nnrc_yields_typed_data
                    cenv env τenv s cenv_ok env_ok tys) as [ds [eqs tyds]].
        unfold nnrc_eval in *.
        assert (rows:exists l, ds = dcoll l
                               /\ Forall (fun d => d ▹ Rec k τl pf) l).
        { destruct ds; try solve [inversion tyds].
          exists l; split; trivial.
          apply Forall_forall; intros x inx.
          apply Col_inv in tyds.
          rewrite Forall_forall in tyds; auto. }
        destruct rows as [l [? typl]]; subst ds.
        assert (records:forall d, In d l -> exists r, d = drec r).
        { intros d ind.
          rewrite Forall_forall in typl.
          specialize (typl d ind).
          destruct d; try solve [inversion typl]; eauto. }
        set (h := group_sum_row_data kl naggs cenv).
        assert (loop:
                  nnrc_core_eval brand_relation_brands cenv env
                                 (nnrc_to_nnrc_base
                                    (NNRCFor t s (group_sum_row t kl naggs)))
                  = Some (dcoll (map h l))).
        { assert (eqm:
                    forall l',
                      (forall d, In d l' -> In d l) ->
                      lift_map
                        (fun d =>
                           nnrc_core_eval
                             brand_relation_brands cenv ((t,d)::env)
                             (nnrc_to_nnrc_base (group_sum_row t kl naggs))) l'
                      = Some (map h l')).
          { induction l' as [|d l' IH]; intros sub; [reflexivity| ].
            cbn [map lift_map].
            destruct (records d) as [r ?]; [apply sub; simpl; auto| ].
            subst d.
            unfold h.
            assert (typr:drec r ▹ Rec k τl pf).
            { rewrite Forall_forall in typl.
              apply typl; apply sub; simpl; auto. }
            rewrite (group_sum_row_eval τcenv t kl naggs naggs_ok
                                        cenv env cenv_ok r
                                        typr subl nd kl_nnaggs).
            rewrite IH by (intros; apply sub; simpl; auto).
            reflexivity. }
          cbn [nnrc_to_nnrc_base nnrc_core_eval].
          rewrite eqs.
          rewrite (eqm l) by auto.
          reflexivity. }
        cbn [nnrc_to_nnrc_base] in loop |- *.
        cbn [nnrc_core_eval].
        cbn [nnrc_core_eval] in loop.
        rewrite loop.
        rewrite (nnrc_group_by_correct cenv env g kl _ _ eqs).
        cbn [olift unary_op_eval].
        unfold group_by_nested_eval_table,
        group_by_nested_eval_keys_partition, group_sum.
        set (key := fun d : data =>
                      match d with
                      | drec r => Some (drec (rproject r kl))
                      | _ => None
                      end).
        assert (keys:forall d, In d l -> key (h d) = key d).
        { intros d ind.
          destruct (records d ind) as [r ?]; subst d.
          unfold key, h; cbn [group_sum_row_data].
          rewrite group_sum_rproject_concat; [reflexivity| | ].
          - rewrite Forall_forall in typl.
            assert (dn:data_normalized brand_relation_brands (drec r))
              by (eapply data_type_normalized; eauto).
            inversion dn; assumption.
          - intros x inx inkl.
            unfold domain in inx; rewrite map_map in inx; simpl in inx.
            eapply kl_nnaggs; eauto. }
        rewrite (group_sum_group_by_map h key key l keys).
        destruct (group_by_nested_eval key l) as [gs| ] eqn:eqgs;
          [ |reflexivity].
        cbn [lift olift].
        unfold to_partitions.
        destruct (group_sum_loop
                    (group_to_partitions g)
                    (group_sum_of_group cn (map fst naggs))
                    (fun kg => (fst kg, map h (snd kg)))
                    (fun d => nnrc_core_eval brand_relation_brands cenv
                                             ((t,d)::env)
                                             (nnrc_to_nnrc_base body))
                    (fun d => nnrc_core_eval brand_relation_brands cenv
                                             ((t,d)::env)
                                             (nnrc_to_nnrc_base body'))
                    gs)
          as [la [lb [eqla [eqlb eql]]]].
        { intros [key_v rows] ing.
          destruct (group_sum_groups key l gs eqgs _ ing)
            as [[d [ind eqk]] incl_rows].
          cbn [fst snd] in *.
          destruct (records d ind) as [r ?]; subst d.
          cbn [key] in eqk; inversion eqk; subst key_v; clear eqk.
          assert (typrows:Forall (fun d => d ▹ Rec k τl pf) rows).
          { apply Forall_forall; intros x inx.
            rewrite Forall_forall in typl; auto. }
          unfold group_to_partitions, group_sum_of_group; cbn [fst snd].
          unfold h.
          rewrite (group_sum_fields_typed kl naggs cenv rows nd typrows).
          cbn [lift].
          rewrite map_length.
          eexists; eexists.
          split; [reflexivity| ].
          split; [reflexivity| ].
          symmetry.
          eapply (group_sum_body_eval
                    brand_relation_brands cenv t g cn kl naggs
                    (rproject r kl)
                    (map (fun na =>
                            (fst na,
                             dnat (group_sum_Z
                                     (map (group_sum_value cenv (snd na))
                                          rows))))
                         naggs)
                    rows g_nkl cn_nkl); [ |exact cn_nnaggs| |exact eqbody| ].
          - intros x inx inn.
            unfold domain in inn; rewrite map_map in inn; simpl in inn.
            eapply kl_nnaggs; eauto.
          - intros n a inn.
            exists (group_sum_Z (map (group_sum_value cenv a) rows)).
            split.
            + exact (group_sum_edot_map
                       (fun a => dnat (group_sum_Z
                                         (map (group_sum_value cenv a) rows)))
                       naggs n a nd inn).
            + eapply group_sum_column_typed; eauto.
          - unfold group_sum_envs, group_sum_old_group, group_sum_new_group.
            cbn [lookup].
            match goal with
            | |- context [if ?c then _ else _] =>
              destruct c as [_|bad]; [ |destruct bad; reflexivity]
            end.
            split; [reflexivity| ].
            split; [reflexivity| ].
            intros x neq.
            match goal with
            | |- context [if ?c then _ else _] =>
              destruct c as [e|_]; [red in e; congruence| ]
            end.
            reflexivity. }
        rewrite eqla, eqlb.
        cbn [lift olift].
        rewrite eql; reflexivity.
    Qed.

    Lemma group_sum_map_fst_combine {A B} (l1:list A) (l2:list B) :
      List.length l1 = List.length l2 ->
      map fst (combine l1 l2) = l1.
    Proof.
      revert l2.
      induction l1 as [|a l1 IH]; destruct l2; simpl;
        intros eqq; try discriminate eqq; trivial.
      rewrite IH; auto.
    Qed.

    Lemma tgroup_sum_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tgroup_sum_fun e).
    Proof.
      destruct e; try reflexivity.
      destruct e1; try reflexivity.
      unfold tgroup_sum_fun; cbv zeta.
      set (aggs := nodup group_sum_agg_dec (group_sum_collect v s e2)).
      set (names := group_sum_names (List.length aggs)).
      destruct (group_sum_names_ok s l (group_sum_count_name :: names))
        eqn:ok; [ |reflexivity].
      destruct (group_sum_body v s group_sum_count_name l
                               (combine names aggs) e2)
        as [body'| ] eqn:eqbody; [ |reflexivity].
      assert (eqn:map fst (combine names aggs) = names).
      { apply group_sum_map_fst_combine.
        unfold names, group_sum_names.
        rewrite map_length, seq_length; reflexivity. }
      apply group_sum_names_ok_inv in ok.
      destruct ok as [nd [ncn [nkl [cnkl gkl]]]].
      rewrite <- eqn at 1.
      apply tgroup_sum_arrow; try rewrite eqn; trivial.
      intros n a inn.
      apply in_combine_r in inn.
      apply nodup_In in inn; exact inn.
    Qed.

  End correctness.

  (** ** The optimizer step *)

  Definition tgroup_sum_step {fruntime:foreign_runtime}
    := mkOptimizerStep
         "group/sum" (* name *)
         "Compute the sums and counts of a grouping with the grouped-sum operator" (* description *)
         "tgroup_sum_fun" (* lemma name *)
         tgroup_sum_fun (* lemma *).

  Definition tgroup_sum_step_correct {model:basic_model}
    := mkOptimizerStepModel tgroup_sum_step tgroup_sum_fun_correctness.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Local Notation V x := (NNRCVar x).
    Local Notation C x := (NNRCGetConstant x).
    Local Notation dot a e := (NNRCUnop (OpDot a) e).
    Local Notation rec1 a e := (NNRCUnop (OpRec a) e).
    Local Notation concat a b := (NNRCBinop OpRecConcat a b).
    Local Notation bag e := (NNRCUnop OpBag e).
    Local Notation count e := (NNRCUnop OpCount e).
    Local Notation natsum e := (NNRCUnop OpNatSum e).

    (* the sum over the rows of the group [t] *)
    Definition group_sum_ex_sum (f:nnrc) : nnrc :=
      natsum (NNRCUnop OpFlatten (NNRCFor "r" (dot "g" (V "t")) f)).

    (* a column that can be null, and a column that cannot *)
    Definition group_sum_ex_x : nnrc :=
      NNRCEither (dot "x" (V "r")) "v" (bag (V "v"))
                 "w" (NNRCConst (dcoll nil)).

    Definition group_sum_ex_y : nnrc := bag (dot "y" (V "r")).

    (* TPC-H q01 in small: two keys, two sums with the same text, another
       sum under a let, and a count *)
    Definition group_sum_ex_body : nnrc :=
      concat
        (rec1 "k1" (dot "a" (V "t")))
        (concat
           (rec1 "k2" (dot "b" (V "t")))
           (concat
              (rec1 "n" (count (dot "g" (V "t"))))
              (concat
                 (rec1 "s1" (group_sum_ex_sum group_sum_ex_x))
                 (concat
                    (rec1 "s2" (group_sum_ex_sum group_sum_ex_x))
                    (NNRCLet "z" (group_sum_ex_sum group_sum_ex_y)
                             (rec1 "s3" (V "z"))))))).

    Definition group_sum_ex (T:nnrc) (body:nnrc) : nnrc :=
      NNRCFor "t" (NNRCGroupBy "g" ("a" :: "b" :: nil) T) body.

    (* the row of the operator: the keys read field by field, and the sums,
       each new field on the left *)
    Definition group_sum_ex_row_loop : nnrc :=
      concat
        (rec1 "sum$1" (NNRCLet "r" (V "t") (natsum group_sum_ex_y)))
        (concat
           (rec1 "sum$0" (NNRCLet "r" (V "t") (natsum group_sum_ex_x)))
           (concat (rec1 "b" (dot "b" (V "t")))
                   (rec1 "a" (dot "a" (V "t"))))).

    Example group_sum_row_two_keys_two_sums :
      group_sum_row "t" ("a" :: "b" :: nil)
                    (("sum$0", ("r", group_sum_ex_x))
                       :: ("sum$1", ("r", group_sum_ex_y)) :: nil)
      = group_sum_ex_row_loop.
    Proof. reflexivity. Qed.

    Definition group_sum_ex_rewritten (T:nnrc) : nnrc :=
      NNRCFor
        "t"
        (NNRCUnop
           (OpGroupSum "count$" ("a" :: "b" :: nil) ("sum$0" :: "sum$1" :: nil))
           (NNRCFor "t" T group_sum_ex_row_loop))
        (concat
           (rec1 "k1" (dot "a" (V "t")))
           (concat
              (rec1 "k2" (dot "b" (V "t")))
              (concat
                 (rec1 "n" (dot "count$" (V "t")))
                 (concat
                    (rec1 "s1" (dot "sum$0" (V "t")))
                    (concat
                       (rec1 "s2" (dot "sum$0" (V "t")))
                       (NNRCLet "z" (dot "sum$1" (V "t"))
                                (rec1 "s3" (V "z")))))))).

    Example group_sum_q01 :
      tgroup_sum_fun (group_sum_ex (C "T") group_sum_ex_body)
      = group_sum_ex_rewritten (C "T").
    Proof. reflexivity. Qed.

    Example group_sum_whole_group :
      let e := group_sum_ex
                 (C "T")
                 (concat (rec1 "w" (V "t")) group_sum_ex_body) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    Example group_sum_under_let :
      let e := group_sum_ex (C "T") (NNRCLet "t" (C "c") group_sum_ex_body) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    Example group_sum_under_for :
      let e := group_sum_ex (C "T") (NNRCFor "t" (C "c") group_sum_ex_body) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    Example group_sum_under_either :
      let e := group_sum_ex
                 (C "T")
                 (NNRCEither (C "c") "t" group_sum_ex_body
                             "u" group_sum_ex_body) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    Example group_sum_not_a_key :
      let e := group_sum_ex
                 (C "T") (concat (rec1 "c" (dot "c" (V "t")))
                                 group_sum_ex_body) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    (* the summed expression uses a variable of the body *)
    Example group_sum_outer_variable :
      let e := group_sum_ex (C "T") (group_sum_ex_sum (bag (V "z"))) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    (* a key has the name of a new field *)
    Example group_sum_key_sum :
      let e := NNRCFor "t" (NNRCGroupBy "g" ("a" :: "sum$0" :: nil) (C "T"))
                       (group_sum_ex_sum group_sum_ex_y) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    Example group_sum_key_count :
      let e := NNRCFor "t" (NNRCGroupBy "g" ("count$" :: nil) (C "T"))
                       (count (dot "g" (V "t"))) in
      tgroup_sum_fun e = e.
    Proof. reflexivity. Qed.

    (* evaluation on a small table: the rows of the two groups are
       interleaved, and one of them has a null *)
    Definition group_sum_ex_row (a b:Z) (x:data) (y:Z) : data :=
      drec (("a", dnat a) :: ("b", dnat b) :: ("x", x) :: ("y", dnat y) :: nil).

    Definition group_sum_ex_table : nnrc :=
      NNRCConst
        (dcoll (group_sum_ex_row 1 10 (dleft (dnat 5)) 100
                :: group_sum_ex_row 2 20 (dleft (dnat 7)) 200
                :: group_sum_ex_row 1 10 (dright dunit) 300 :: nil)).

    Definition group_sum_ex_out (k1 k2 n s1 s3:Z) : data :=
      drec (("k1", dnat k1) :: ("k2", dnat k2) :: ("n", dnat n)
                            :: ("s1", dnat s1) :: ("s2", dnat s1)
                            :: ("s3", dnat s3) :: nil).

    Definition group_sum_ex_result : data :=
      dcoll (group_sum_ex_out 2 20 1 7 200
             :: group_sum_ex_out 1 10 2 5 400 :: nil).

    Example group_sum_eval :
      @nnrc_eval _ nil nil nil
                 (group_sum_ex group_sum_ex_table group_sum_ex_body)
      = Some group_sum_ex_result
      /\ @nnrc_eval _ nil nil nil
                   (tgroup_sum_fun
                      (group_sum_ex group_sum_ex_table group_sum_ex_body))
         = Some group_sum_ex_result.
    Proof. split; reflexivity. Qed.

    Example group_sum_eval_rewritten :
      tgroup_sum_fun (group_sum_ex group_sum_ex_table group_sum_ex_body)
      = group_sum_ex_rewritten group_sum_ex_table.
    Proof. reflexivity. Qed.

  End examples.

End NNRCGroupSum.
