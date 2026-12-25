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
Require Import OptimizerStep.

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

  (** ** Correctness *)

  (** *** Records *)

  (* reading a field, in a record of data or of types *)
  Lemma first_key_lookup_rproject {A} (r:list (string*A)) ks k :
    In k ks ->
    assoc_lookupr string_eqdec (rproject r ks) k
    = assoc_lookupr string_eqdec r k.
  Proof.
    intros ink.
    induction r as [|[a v] r IHr]; [reflexivity| ].
    unfold rproject; cbn [filter fst]; fold (rproject r ks).
    destruct (in_dec string_dec a ks) as [ina|nina].
    - simpl; rewrite IHr; reflexivity.
    - simpl; rewrite IHr.
      destruct (assoc_lookupr string_eqdec r k); trivial.
      destruct (string_eqdec k a) as [e| ]; trivial.
      red in e; subst a; tauto.
  Qed.

  (* a key of the group record is the key of the row *)
  Lemma first_key_group_key {A} (r:list (string*A)) ks g k X :
    In k ks ->
    k <> g ->
    edot (rec_concat_sort (rproject r ks) ((g,X)::nil)) k = edot r k.
  Proof.
    intros ink neq.
    rewrite <- (first_key_lookup_rproject r ks k ink : edot (rproject r ks) k = edot r k).
    unfold edot, rec_concat_sort.
    rewrite assoc_lookupr_drec_sort.
    induction (rproject r ks) as [|[a v] l IHl]; simpl.
    - destruct (string_eqdec k g); [congruence|reflexivity].
    - replace (assoc_lookupr string_eqdec (l ++ (g,X)::nil) k)
        with (assoc_lookupr string_eqdec l k) by (symmetry; exact IHl).
      reflexivity.
  Qed.

  (* and the partition field is the rows *)
  Lemma first_key_group_rows {A} (l:list (string*A)) g X :
    edot (rec_concat_sort l ((g,X)::nil)) g = Some X.
  Proof.
    unfold edot, rec_concat_sort.
    rewrite assoc_lookupr_drec_sort.
    induction l as [|[a v] l IHl]; simpl.
    - destruct (string_eqdec g g); [reflexivity|congruence].
    - replace (assoc_lookupr string_eqdec (l ++ (g,X)::nil) g)
        with (Some X) by (symmetry; exact IHl).
      reflexivity.
  Qed.

  (** *** Values *)

  Lemma first_key_match_inv {fruntime:foreign_runtime} t g ks ed xl el k :
    first_key_match t g ks ed xl el = Some k ->
    ed = NNRCBinop OpBagNth (NNRCUnop (OpDot g) (NNRCVar t))
                   (NNRCConst (dnat 0%Z))
    /\ el = NNRCUnop (OpDot k) (NNRCVar xl)
    /\ In k ks
    /\ k <> g.
  Proof.
    unfold first_key_match; intros eqq.
    destruct ed; try discriminate eqq.
    destruct b; try discriminate eqq.
    destruct ed1; try discriminate eqq.
    destruct u; try discriminate eqq.
    destruct ed1; try discriminate eqq.
    destruct ed2; try discriminate eqq.
    destruct d; try discriminate eqq.
    destruct z; try discriminate eqq.
    destruct el; try discriminate eqq.
    destruct u; try discriminate eqq.
    destruct el; try discriminate eqq.
    destruct (string_dec v t); try discriminate eqq.
    destruct (string_dec s g); try discriminate eqq.
    destruct (string_dec v0 xl); try discriminate eqq.
    destruct (in_dec string_dec s0 ks); try discriminate eqq.
    destruct (string_dec s0 g); try discriminate eqq.
    inversion eqq; subst; auto.
  Qed.

  Section semantics.
    Context {fruntime:foreign_runtime}.
    Context (h:list (string*string)) (cenv:bindings).

    Local Notation cev env e :=
      (@nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e)).

    (* a group of a grouping by [ks]: it has a first row, and its key is the
       key of that row *)
    Definition first_key_group (g:string) (ks:list string) (d:data) : Prop :=
      exists r rows,
        d = drec (rec_concat_sort (rproject r ks)
                                  ((g, dcoll (drec r :: rows))::nil)).

    Lemma first_key_lift_map_In {A B} (f:A -> option B) l l' y :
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

    Lemma first_key_lift_filter_In {A} (f:A -> option bool) l l' :
      lift_filter f l = Some l' ->
      (forall x, In x l' -> f x = Some true)
      /\ (forall x, In x l -> f x = Some true -> In x l').
    Proof.
      revert l'.
      induction l as [|a l IHl]; simpl; intros l' eqq.
      - inversion eqq; subst; split; simpl; tauto.
      - destruct (f a) as [b| ] eqn:eqa; try discriminate eqq.
        destruct (lift_filter f l) as [r| ]; try discriminate eqq.
        destruct (IHl _ eq_refl) as [sound complete].
        assert (l' = if b then a::r else r) by (destruct b; congruence).
        subst l'; clear eqq.
        split.
        + intros x inn.
          destruct b; [destruct inn; [subst; trivial| ] | ]; auto.
        + intros x [?|inn] fx.
          * subst a.
            assert (b = true) by congruence; subst b; simpl; auto.
          * destruct b; simpl; auto.
    Qed.

    Lemma first_key_groups g ks l groups :
      group_by_nested_eval_table g ks l = Some groups ->
      forall d, In d groups -> first_key_group g ks d.
    Proof.
      unfold group_by_nested_eval_table, group_by_nested_eval_keys_partition,
      group_by_nested_eval, to_partitions.
      set (kf := fun d : data =>
                   match d with
                   | drec r => Some (drec (rproject r ks))
                   | _ => None
                   end).
      intros eqq d ind.
      apply some_olift in eqq; destruct eqq as [gs eqgs eqgr].
      symmetry in eqgr.
      destruct (first_key_lift_map_In _ _ _ _ eqgr ind) as [[kv rows] [ing eqd]].
      apply some_olift in eqgs; destruct eqgs as [keys eqkeys eqgs].
      symmetry in eqgs.
      apply some_lift in eqkeys; destruct eqkeys as [dupkeys eqdup ?]; subst keys.
      destruct (first_key_lift_map_In _ _ _ _ eqgs ing) as [kv' [inkv eqg]].
      apply some_olift in eqg; destruct eqg as [G eqG eqp].
      inversion eqp; subst kv' G; clear eqp.
      assert (inkv':In kv dupkeys)
        by (eapply sublist_In; [apply bdistinct_sublist|exact inkv]).
      destruct (first_key_lift_map_In _ _ _ _ eqdup inkv') as [d0 [ind0 eqk0]].
      unfold group_of_key in eqG.
      destruct (first_key_lift_filter_In _ _ _ eqG) as [sound complete].
      (* every row of the group has the key [kv] *)
      assert (row:forall x, In x rows -> exists r, x = drec r /\ kv = drec (rproject r ks)).
      { intros x inx.
        specialize (sound x inx).
        unfold key_is_eq_r, kf in sound.
        destruct x; try discriminate sound.
        cbn [olift2] in sound.
        destruct (data_eq_dec (drec (rproject l0 ks)) kv) as [e| ];
          [ |discriminate sound].
        exists l0; split; [reflexivity|symmetry; exact e]. }
      (* and there is one *)
      assert (some:In d0 rows).
      { apply complete; trivial.
        unfold key_is_eq_r; rewrite eqk0; simpl.
        destruct (data_eq_dec kv kv); congruence. }
      destruct rows as [|x rows]; [destruct some| ].
      destruct (row x) as [r [? eqkv]]; [simpl; auto| ].
      subst x kv.
      unfold group_to_partitions in eqd; simpl in eqd.
      inversion eqd.
      exists r, rows; reflexivity.
    Qed.

    Lemma first_key_group_eval t g ks gd (gg:first_key_group g ks gd) e : forall env,
      lookup equiv_dec env t = Some gd ->
      cev env (first_key t g ks e) = cev env e.
    Proof.
      induction e; intros env look; cbn [first_key nnrc_to_nnrc_base];
        try reflexivity.
      - simpl; rewrite IHe1, IHe2; trivial.
      - simpl; rewrite IHe; trivial.
      - simpl; rewrite IHe1 by trivial.
        destruct (cev env e1); trivial.
        destruct (string_dec v t); trivial.
        apply IHe2; simpl.
        destruct (equiv_dec t v); [congruence|trivial].
      - simpl; rewrite IHe1 by trivial.
        destruct (cev env e1) as [d| ]; trivial.
        destruct d; trivial.
        f_equal.
        apply lift_map_ext; intros x _.
        destruct (string_dec v t); trivial.
        apply IHe2; simpl.
        destruct (equiv_dec t v); [congruence|trivial].
      - simpl; rewrite IHe1, IHe2, IHe3; trivial.
      - destruct (first_key_match t g ks e1 v e2) as [k| ] eqn:isk.
        + apply first_key_match_inv in isk.
          destruct isk as [? [? [ink neq]]]; subst e1 e2.
          destruct gg as [r [rows ?]]; subst gd.
          unfold var in *.
          cbn [nnrc_to_nnrc_base nnrc_core_eval].
          rewrite look; cbn [olift olift2 unary_op_eval].
          rewrite first_key_group_rows.
          simpl.
          destruct (equiv_dec v v) as [_|bad]; [ |congruence].
          simpl.
          rewrite first_key_group_key; trivial.
        + cbn [nnrc_to_nnrc_base nnrc_core_eval].
          rewrite IHe1 by trivial.
          destruct (cev env e1) as [d| ]; trivial.
          destruct d; trivial.
          * destruct (string_dec v t); trivial.
            apply IHe2; simpl.
            destruct (equiv_dec t v); [congruence|trivial].
          * destruct (string_dec v0 t); trivial.
            apply IHe3; simpl.
            destruct (equiv_dec t v0); [congruence|trivial].
      - unfold nnrc_group_by; simpl.
        rewrite IHe; trivial.
    Qed.

    (* the loop of the rewrite *)
    Lemma first_key_loop_eval t g ks s body env :
      cev env (NNRCFor t (NNRCGroupBy g ks s) (first_key t g ks body))
      = cev env (NNRCFor t (NNRCGroupBy g ks s) body).
    Proof.
      cbn [nnrc_to_nnrc_base nnrc_core_eval].
      destruct (nnrc_core_eval h cenv env (nnrc_group_by g ks (nnrc_to_nnrc_base s)))
        as [dg| ] eqn:eqg; trivial.
      destruct dg as [ | | | | | groups | | | | | ]; trivial.
      f_equal.
      apply lift_map_ext; intros gd ingd.
      assert (gg:first_key_group g ks gd).
      { destruct (cev env s) as [ds| ] eqn:eqs.
        - destruct ds as [ | | | | | rows | | | | | ];
            try (unfold nnrc_group_by in eqg; cbn [nnrc_core_eval] in eqg;
                 rewrite eqs in eqg; discriminate eqg).
          rewrite (nnrc_group_by_correct cenv env g ks _ _ eqs) in eqg.
          apply some_lift in eqg; destruct eqg as [groups' eqt eqq].
          inversion eqq; subst groups'.
          eapply first_key_groups; eauto.
        - rewrite (nnrc_group_by_correct_none cenv env g ks _ eqs) in eqg.
          discriminate eqg. }
      apply (first_key_group_eval t g ks gd gg).
      simpl.
      match_destr; congruence.
    Qed.

  End semantics.

  (** *** Types *)

  Section typing.
    Context {m:basic_model}.
    Context (τc:tbindings).

    Lemma first_key_type t g ks {k τl pf pf'} e : forall Γ τ,
      lookup equiv_dec Γ t
      = Some (Rec Closed (rec_concat_sort (rproject τl ks)
                                          ((g, Coll (Rec k τl pf))::nil)) pf') ->
      nnrc_type τc Γ e τ ->
      nnrc_type τc Γ (first_key t g ks e) τ.
    Proof.
      induction e; intros Γ τ look ty; cbn [first_key]; try exact ty.
      - unfold nnrc_type in *; simpl in *; invcs ty.
        econstructor; eauto.
      - unfold nnrc_type in *; simpl in *; invcs ty.
        econstructor; eauto.
      - unfold nnrc_type in *; simpl in *; invcs ty.
        econstructor; [apply IHe1; eauto| ].
        destruct (string_dec v t); trivial.
        apply IHe2; trivial; simpl.
        destruct (equiv_dec t v); [congruence|trivial].
      - unfold nnrc_type in *; simpl in *; invcs ty.
        econstructor; [apply IHe1; eauto| ].
        destruct (string_dec v t); trivial.
        apply IHe2; trivial; simpl.
        destruct (equiv_dec t v); [congruence|trivial].
      - unfold nnrc_type in *; simpl in *; invcs ty.
        econstructor; eauto.
      - destruct (first_key_match t g ks e1 v e2) as [f| ] eqn:isk.
        + apply first_key_match_inv in isk.
          destruct isk as [? [? [ink neq]]]; subst e1 e2.
          unfold nnrc_type in *; simpl in *.
          invcs ty.
          match goal with
          | [H:nnrc_core_type _ _ (NNRCBinop _ _ _) _ |- _] => invcs H
          end.
          match goal with [H:binary_op_type _ _ _ _ |- _] => invcs H end.
          match goal with
          | [H:nnrc_core_type _ _ (NNRCUnop (OpDot g) _) _ |- _] => invcs H
          end.
          match goal with [H:unary_op_type (OpDot g) _ _ |- _] => invcs H end.
          match goal with
          | [H:nnrc_core_type _ _ (NNRCUnop (OpDot f) _) _ |- _] => invcs H
          end.
          match goal with [H:unary_op_type (OpDot f) _ _ |- _] => invcs H end.
          repeat match goal with
                 | [H:nnrc_core_type _ _ (NNRCVar _) _ |- _] => invcs H
                 end.
          unfold var in *.
          econstructor; [ |econstructor; exact look].
          econstructor.
          rtype_equalizer; subst.
          unfold tdot in *.
          rewrite first_key_group_key; trivial.
          (* the type of the rows *)
          repeat match goal with
                 | [H:lookup _ ((v,_)::_) v = Some _ |- _] =>
                   simpl in H;
                   destruct (equiv_dec v v) as [_|bad] in H; [ |congruence];
                   invcs H
                 end.
          match goal with
          | [H:lookup equiv_dec Γ t = Some (Rec _ _ _) |- _] =>
            rewrite look in H; invcs H
          end.
          rtype_equalizer; subst.
          match goal with
          | [H:edot (rec_concat_sort _ _) g = Some _ |- _] =>
            rewrite first_key_group_rows in H; invcs H
          end.
          rtype_equalizer; subst.
          assumption.
        + unfold nnrc_type in *; simpl in *; invcs ty.
          econstructor; [apply IHe1; eauto| | ].
          * destruct (string_dec v t); trivial.
            apply IHe2; trivial; simpl.
            destruct (equiv_dec t v); [congruence|trivial].
          * destruct (string_dec v0 t); trivial.
            apply IHe3; trivial; simpl.
            destruct (equiv_dec t v0); [congruence|trivial].
      - apply type_NNRCGroupBy_inv in ty.
        destruct ty as [k0 [τl0 [pf0 [? [subl ty]]]]]; subst τ.
        apply type_NNRCGroupBy; auto.
    Qed.

  End typing.

  Section correctness.
    Context {m:basic_model}.

    Lemma tgroup_first_key_arrow t g ks s body :
      tnnrc_rewrites_to (NNRCFor t (NNRCGroupBy g ks s) body)
                        (NNRCFor t (NNRCGroupBy g ks s) (first_key t g ks body)).
    Proof.
      intros τcenv τenv τout ty.
      split.
      - unfold nnrc_type in ty; cbn [nnrc_to_nnrc_base] in ty; invcs ty.
        match goal with
        | [H:nnrc_core_type _ _ (nnrc_group_by _ _ _) _ |- _] =>
          rename H into tyg
        end.
        assert (tyg':=tyg).
        apply (type_NNRCGroupBy_inv τcenv τenv g ks s) in tyg'.
        destruct tyg' as [k [τl [pf [eqt [subl tys]]]]].
        unfold GroupBy_type in eqt.
        assert (eqr:τ₁ = Rec Closed
                               (rec_concat_sort (rproject τl ks)
                                                ((g, Coll (Rec k τl pf))::nil))
                               rec_sort_pf)
          by (apply rtype_fequal; inversion eqt; assumption).
        unfold nnrc_type; cbn [nnrc_to_nnrc_base].
        econstructor; [exact tyg| ].
        eapply first_key_type; [ |eassumption].
        simpl.
        match_destr; [ |congruence].
        f_equal; exact eqr.
      - intros cenv env _ _.
        symmetry; apply first_key_loop_eval.
    Qed.

    Lemma tgroup_first_key_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tgroup_first_key_fun e).
    Proof.
      destruct e; try reflexivity.
      destruct e1; try reflexivity.
      apply tgroup_first_key_arrow.
    Qed.

  End correctness.

  (** ** The optimizer step *)

  Definition tgroup_first_key_step {fruntime:foreign_runtime}
    := mkOptimizerStep
         "group/first key" (* name *)
         "Read the key of a group from the group record instead of its first row" (* description *)
         "tgroup_first_key_fun" (* lemma name *)
         tgroup_first_key_fun (* lemma *).

  Definition tgroup_first_key_step_correct {model:basic_model}
    := mkOptimizerStepModel tgroup_first_key_step tgroup_first_key_fun_correctness.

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
