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
Require Import EquivDec.
Require Import TNNRCEq.
Require Import TNNRCRewrite.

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

  (** ** Correctness *)
  Section correctness.
  Context {m:basic_model}.

  Definition group_lookup_field (k:string) (d:data) : option data :=
    match d with
    | drec r => edot r k
    | _ => None
    end.

  Definition group_lookup_group (p k:string) (x:data) (G:list data) : data :=
    drec (rec_concat_sort ((k,x)::nil) ((p,dcoll G)::nil)).

  Lemma group_lookup_rproject k (r:list (string*data)) x :
    NoDup (domain r) ->
    edot r k = Some x ->
    rproject r (k::nil) = (k,x)::nil.
  Proof.
    unfold edot.
    induction r as [|[a d] r IHr]; intros nd eqq; [discriminate eqq| ].
    unfold rproject; cbn [filter fst]; fold (rproject r (k::nil)).
    simpl in nd; inversion nd as [|? ? nin nd']; subst.
    simpl in eqq.
    destruct (in_dec string_dec a (k::nil)) as [ink|nink].
    - destruct ink as [ak|[]]; subst a.
      assert (none:rproject r (k::nil) = nil).
      { clear -nin.
        induction r as [|[b e] r IHr]; [reflexivity| ].
        unfold rproject; cbn [filter fst]; fold (rproject r (k::nil)).
        destruct (in_dec string_dec b (k::nil)) as [inb|ninb].
        - destruct inb as [kb|[]]; subst b.
          elim nin; simpl; auto.
        - apply IHr; intros inn; apply nin; simpl; auto. }
      rewrite none.
      destruct (assoc_lookupr string_eqdec r k) as [d'| ] eqn:look.
      + apply assoc_lookupr_in in look.
        elim nin.
        apply in_dom in look; trivial.
      + destruct (string_eqdec k k); [ |congruence].
        inversion eqq; reflexivity.
    - destruct (assoc_lookupr string_eqdec r k) as [d'| ] eqn:look.
      + apply IHr; trivial; rewrite <- eqq; exact look.
      + destruct (string_eqdec k a) as [e| ]; [|discriminate eqq].
        elim nink; simpl; left; exact e.
  Qed.

  Lemma group_lookup_lift_map {A B} (f:A -> option B) l :
    (forall a, In a l -> exists b, f a = Some b) ->
    exists l', lift_map f l = Some l'
               /\ (forall b, In b l' <-> exists a, In a l /\ f a = Some b).
  Proof.
    induction l as [|a l IHl]; simpl; intros H.
    - exists nil; split; [reflexivity| ].
      intros b; split; [intros [] | intros [? [[] ?]]].
    - destruct IHl as [l' [eql inl]]; [auto| ].
      destruct (H a) as [b eqb]; [auto| ].
      rewrite eqb, eql; simpl.
      exists (b::l'); split; [reflexivity| ].
      intros b'; simpl; rewrite inl; split.
      + intros [?|[a' [? ?]]]; subst; eauto.
      + intros [a' [[?|?] eqa]]; subst.
        * left; congruence.
        * right; eauto.
  Qed.

  Lemma group_lookup_flatten {A} (f:A -> option data) l :
    (forall a, In a l -> exists z, f a = Some (dcoll z)) ->
    exists l' L,
      lift_map f l = Some l' /\ oflatten l' = Some L
      /\ (forall y, In y L <-> exists a z, In a l /\ f a = Some (dcoll z) /\ In y z).
  Proof.
    induction l as [|a l IHl]; simpl; intros H.
    - exists nil, nil; split; [reflexivity| ]; split; [reflexivity| ].
      intros y; split; [intros [] | intros [? [? [[] ?]]]].
    - destruct IHl as [l' [L [eql [eqf inl]]]]; [auto| ].
      destruct (H a) as [z eqz]; [auto| ].
      rewrite eqz, eql; simpl.
      exists (dcoll z::l'), (z++L); split; [reflexivity| ].
      split; [apply oflatten_cons; trivial| ].
      intros y; rewrite in_app_iff, inl; split.
      + intros [?|[a' [z' [? [? ?]]]]]; [exists a, z|exists a', z']; auto.
      + intros [a' [z' [[?|?] [eqa iny]]]].
        * subst a'; left; congruence.
        * right; eauto.
  Qed.

  (** A lookup is the rows of the bag with that key. *)
  Lemma group_lookup_bag k l x :
    (forall d, In d l -> exists z, group_lookup_field k d = Some z) ->
    exists G, bag_lookup k l x = Some G
              /\ (forall d, In d G <-> In d l /\ group_lookup_field k d = Some x).
  Proof.
    unfold bag_lookup.
    induction l as [|a l IHl]; simpl; intros H.
    - exists nil; split; [reflexivity| ].
      intros d; simpl; tauto.
    - destruct IHl as [G [eqG inG]]; [auto| ].
      destruct (H a) as [z eqz]; [auto| ].
      destruct a; try discriminate eqz; simpl in eqz.
      rewrite eqz, eqG; simpl.
      destruct (data_eq_dec z x) as [zx|zx]; simpl.
      + subst z.
        eexists; split; [reflexivity| ].
        intros d; simpl; rewrite inG; split.
        * intros [?|[? ?]]; subst; auto.
        * intros [[?|?] ?]; auto.
      + exists G; split; [reflexivity| ].
        intros d; rewrite inG; split.
        * intros [? ?]; auto.
        * intros [[?|?] fd]; auto.
          subst d; simpl in fd; congruence.
  Qed.

  (** The groups of a grouping on one key are the lookups of its values. *)
  Lemma group_lookup_groups p k l :
    (forall d, In d l -> exists r z, d = drec r /\ NoDup (domain r) /\ edot r k = Some z) ->
    exists groups,
      group_by_nested_eval_table p (k::nil) l = Some groups
      /\ (forall gd,
             In gd groups <->
             exists d x G, In d l /\ group_lookup_field k d = Some x
                           /\ bag_lookup k l x = Some G
                           /\ gd = group_lookup_group p k x G).
  Proof.
    intros rows.
    assert (fields:forall d, In d l -> exists z, group_lookup_field k d = Some z).
    { intros d inn.
      destruct (rows d inn) as [r [z [? [_ ?]]]]; subst d; simpl; eauto. }
    set (kf := fun d : data =>
                 match d with
                 | drec r => Some (drec (rproject r (k::nil)))
                 | _ => None
                 end).
    assert (kfeq:forall d x, In d l -> group_lookup_field k d = Some x ->
                             kf d = Some (drec ((k,x)::nil))).
    { intros d x inn fd.
      destruct (rows d inn) as [r [z [? [nd eqz]]]]; subst d; simpl in *.
      rewrite (group_lookup_rproject k r x); trivial. }
    destruct (group_lookup_lift_map kf l) as [ks [eqks inks]].
    { intros d inn.
      destruct (fields d inn) as [x fd].
      eauto. }
    assert (keys:forall kv, In kv (bdistinct ks) <->
                            exists d x, In d l /\ group_lookup_field k d = Some x
                                        /\ kv = drec ((k,x)::nil)).
    { intros kv.
      assert (same:In kv (bdistinct ks) <-> In kv ks).
      { split; [|apply bdistinct_same_elemts].
        apply sublist_In, bdistinct_sublist. }
      rewrite same, inks; split.
      - intros [d [inn eqkv]].
        destruct (fields d inn) as [x fd].
        rewrite (kfeq _ _ inn fd) in eqkv; inversion eqkv; eauto.
      - intros [d [x [inn [fd ?]]]]; subst kv; eauto. }
    set (gf := fun kv => olift (fun group => Some (kv, group)) (group_of_key kf kv l)).
    assert (gfeq:forall x G, bag_lookup k l x = Some G ->
                             gf (drec ((k,x)::nil)) = Some (drec ((k,x)::nil), G)).
    { intros x G look.
      unfold gf, group_of_key.
      replace (lift_filter (fun d => key_is_eq_r kf d (drec ((k,x)::nil))) l)
        with (bag_lookup k l x).
      - rewrite look; reflexivity.
      - unfold bag_lookup.
        apply lift_filter_ext; intros d inn.
        destruct (fields d inn) as [z fd].
        unfold key_is_eq_r; rewrite (kfeq _ _ inn fd).
        destruct d; try discriminate fd; simpl in fd.
        rewrite fd; cbn [olift2 lift].
        destruct (data_eq_dec (drec ((k,z)::nil)) (drec ((k,x)::nil))) as [e|ne];
          destruct (data_eq_dec z x) as [zx|zx]; trivial.
        * exfalso; inversion e; congruence.
        * exfalso; apply ne; subst z; reflexivity. }
    destruct (group_lookup_lift_map gf (bdistinct ks)) as [gs [eqgs ings]].
    { intros kv inn.
      apply keys in inn; destruct inn as [d [x [inn [fd ?]]]]; subst kv.
      destruct (group_lookup_bag k l x fields) as [G [look _]].
      eauto. }
    assert (gsin:forall g, In g gs <->
                           exists d x G, In d l /\ group_lookup_field k d = Some x
                                         /\ bag_lookup k l x = Some G
                                         /\ g = (drec ((k,x)::nil), G)).
    { intros g; rewrite ings; split.
      - intros [kv [inn eqg]].
        apply keys in inn; destruct inn as [d [x [inn [fd ?]]]]; subst kv.
        destruct (group_lookup_bag k l x fields) as [G [look _]].
        rewrite (gfeq _ _ look) in eqg; inversion eqg.
        exists d, x, G; auto.
      - intros [d [x [G [inn [fd [look ?]]]]]]; subst g.
        exists (drec ((k,x)::nil)); split.
        + apply keys; eauto.
        + apply gfeq; trivial. }
    destruct (group_lookup_lift_map (group_to_partitions p) gs) as [groups [eqgr ingr]].
    { intros g inn.
      apply gsin in inn; destruct inn as [d [x [G [_ [_ [_ ?]]]]]]; subst g.
      unfold group_to_partitions; simpl; eauto. }
    exists groups; split.
    - unfold group_by_nested_eval_table, group_by_nested_eval_keys_partition,
      group_by_nested_eval, to_partitions.
      fold kf; fold gf.
      rewrite eqks; simpl.
      rewrite eqgs; simpl.
      exact eqgr.
    - intros gd; rewrite ingr; split.
      + intros [g [inn eqg]].
        apply gsin in inn; destruct inn as [d [x [G [inn [fd [look ?]]]]]]; subst g.
        unfold group_to_partitions in eqg; simpl fst in eqg; simpl snd in eqg.
        inversion eqg.
        exists d, x, G; auto.
      + intros [d [x [G [inn [fd [look ?]]]]]]; subst gd.
        exists (drec ((k,x)::nil), G); split.
        * apply gsin; exists d, x, G; auto.
        * reflexivity.
  Qed.

  Lemma group_lookup_edot p k x (X:data) :
    edot (rec_concat_sort ((k,x)::nil) ((p,X)::nil)) p = Some X.
  Proof.
    unfold edot, rec_concat_sort.
    rewrite assoc_lookupr_drec_sort; simpl.
    destruct (string_eqdec p p); [reflexivity|congruence].
  Qed.

  Lemma group_lookup_tdot p (τ:list (string*rtype)) (X:rtype) :
    tdot (rec_concat_sort τ ((p,X)::nil)) p = Some X.
  Proof.
    unfold tdot, edot, rec_concat_sort.
    rewrite assoc_lookupr_drec_sort.
    induction τ as [|[a b] τ IHτ]; simpl.
    - destruct (string_eqdec p p); [reflexivity|congruence].
    - change (assoc_lookupr ODT_eqdec (τ ++ (p,X)::nil) p)
        with (assoc_lookupr string_eqdec (τ ++ (p,X)::nil) p) in IHτ.
      rewrite IHτ; reflexivity.
  Qed.

  Lemma group_lookup_equiv_bind {B} fv x (b:B) l1 l2 :
    lookup_equiv_on (remove string_eqdec x fv) l1 l2 ->
    lookup_equiv_on fv ((x,b)::l1) ((x,b)::l2).
  Proof.
    intros eqq v inn; simpl.
    destruct (string_eqdec v x) as [e|neq]; trivial.
    apply eqq.
    apply in_in_remove; trivial.
  Qed.

  Lemma group_lookup_type_free_vars τc τ1 τ2 e τ :
    lookup_equiv_on (nnrc_free_vars e) τ1 τ2 ->
    nnrc_core_type τc τ1 e τ ->
    nnrc_core_type τc τ2 e τ.
  Proof.
    intros eqq typ.
    revert τ2 eqq.
    induction typ; simpl; intros τ2' eqq;
      repeat match goal with
             | [H:lookup_equiv_on (_ ++ _) _ _ |- _ ] =>
               apply lookup_equiv_on_dom_app in H; destruct H
             end.
    - constructor; trivial.
    - constructor. rewrite <- eqq; simpl; auto.
    - constructor; trivial.
    - econstructor; eauto.
    - econstructor; eauto.
    - econstructor; eauto.
      apply IHtyp2.
      apply group_lookup_equiv_bind; trivial.
    - econstructor; eauto.
      apply IHtyp2.
      apply group_lookup_equiv_bind; trivial.
    - econstructor; eauto.
    - econstructor; eauto.
      + apply IHtyp2. apply group_lookup_equiv_bind; trivial.
      + apply IHtyp3. apply group_lookup_equiv_bind; trivial.
  Qed.

  (* [g] is not read by [c]: its binding below the one of [t] does not matter *)
  Lemma group_lookup_skip {A} (t g:var) (c:nnrc) (a b:A) l :
    ~ In g (nnrc_free_vars c) ->
    lookup_equiv_on (nnrc_free_vars (nnrc_to_nnrc_base c))
                    ((t,a)::(g,b)::l) ((t,a)::l).
  Proof.
    intros nin v inn; simpl.
    rewrite <- nnrc_to_nnrc_base_free_vars_same in inn.
    destruct (string_eqdec v t); trivial.
    destruct (string_eqdec v g) as [e| ]; trivial.
    elim nin.
    replace g with v by apply e; trivial.
  Qed.

  Ltac group_lookup_coll :=
    rtype_equalizer; subst;
    repeat match goal with
           | [H:proj1_sig _ = Coll₀ (proj1_sig _) |- _] =>
             apply Coll_right_inv in H; subst
           end.

  Lemma tcontains_group_lookup_arrow (f:string) (v:nnrc) (g:var) (p k:string)
        (s:nnrc) (t:var) (c:nnrc) (xl xr:var) (er:nnrc) :
    t <> g ->
    ~ In g (nnrc_free_vars c) ->
    tnnrc_rewrites_to
      (NNRCBinop
         OpContains (NNRCUnop (OpRec f) v)
         (NNRCUnop
            OpFlatten
            (NNRCFor
               g (NNRCGroupBy p (k::nil) s)
               (NNRCLet
                  t (NNRCUnop (OpDot p) (NNRCVar g))
                  (NNRCIf
                     c
                     (NNRCUnop
                        OpBag
                        (NNRCUnop
                           (OpRec f)
                           (NNRCEither
                              (NNRCBinop OpBagNth (NNRCVar t) (NNRCConst (dnat 0%Z)))
                              xl (NNRCUnop (OpDot k) (NNRCVar xl)) xr er)))
                     (NNRCConst (dcoll nil)))))))
      (NNRCLet t (NNRCBinop (OpBagLookup k) s v)
               (NNRCIf (NNRCBinop OpLt (NNRCConst (dnat 0%Z))
                                  (NNRCUnop OpCount (NNRCVar t)))
                       c
                       (NNRCConst (dbool false)))).
  Proof.
    intros tg gfree τcenv τenv τout ty.
    unfold nnrc_type in ty.
    Opaque nnrc_group_by.
    simpl in ty.
    invcs ty.
    match goal with [H:binary_op_type OpContains _ _ _ |- _] => invcs H end.
    match goal with [H:nnrc_core_type _ _ (NNRCUnop (OpRec _) _) _ |- _] => invcs H end.
    match goal with [H:unary_op_type (OpRec _) _ _ |- _] => invcs H end.
    match goal with
    | [H:nnrc_core_type _ _ (NNRCUnop OpFlatten _) _ |- _] => invcs H
    end.
    match goal with [H:unary_op_type OpFlatten _ _ |- _] => invcs H end.
    match goal with [H:nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _] => invcs H end.
    group_lookup_coll.
    match goal with
    | [Hgb:nnrc_core_type _ _ (nnrc_group_by _ _ _) (Coll ?τ),
       Hb:nnrc_core_type _ _ (NNRCLet _ _ _) _ |- _] =>
      rename Hgb into tygb, Hb into tybody, τ into τg
    end.
    Transparent nnrc_group_by.
    assert (tygb':nnrc_type τcenv τenv (NNRCGroupBy p (k::nil) s) (Coll τg))
      by exact tygb.
    apply type_NNRCGroupBy_inv in tygb'.
    destruct tygb' as [κ [τl [pfl [eqg [subk tys]]]]].
    unfold GroupBy_type in eqg.
    apply (f_equal (@proj1_sig _ _)) in eqg; simpl in eqg.
    injection eqg as eqg.
    match type of eqg with
    | proj1_sig τg = _ =>
      assert (eqg':τg = Rec Closed
                           (rec_concat_sort (rproject τl (k::nil))
                                            ((p, Coll (Rec κ τl pfl))::nil))
                           rec_sort_pf) by (apply rtype_fequal; exact eqg)
    end.
    clear eqg; subst τg.
    unfold nnrc_type in tys.
    invcs tybody.
    match goal with
    | [H:nnrc_core_type _ _ (NNRCUnop (OpDot p) _) ?τ,
       Hif:nnrc_core_type _ _ (NNRCIf _ _ _) _ |- _] =>
      rename H into tydot, Hif into tyif, τ into τt
    end.
    invcs tydot.
    match goal with [H:unary_op_type (OpDot _) _ _ |- _] => invcs H end.
    match goal with [H:nnrc_core_type _ _ (NNRCVar g) _ |- _] => invcs H end.
    match goal with
    | [H:lookup _ ((g,_)::_) g = Some ?X |- _] =>
      simpl in H;
        match type of H with (if ?q then _ else _) = _ =>
          destruct q as [_|neq]; [ |elim neq; reflexivity] end;
        match type of H with
        | Some ?A = Some ?B =>
          assert (eqr:A = B) by congruence; clear H;
            apply Rec_inv in eqr; destruct eqr; subst
        end
    end.
    match goal with
    | [H:tdot _ p = Some _ |- _] =>
      rewrite group_lookup_tdot in H; injection H as H; subst
    end.
    invcs tyif.
    match goal with
    | [H:nnrc_core_type _ _ (nnrc_to_nnrc_base c) Bool,
       Hb:nnrc_core_type _ _ (NNRCUnop OpBag _) _ |- _] =>
      rename H into tyc, Hb into tybag
    end.
    invcs tybag.
    match goal with [H:unary_op_type OpBag _ _ |- _] => invcs H end.
    group_lookup_coll.
    match goal with
    | [H:nnrc_core_type _ _ (NNRCUnop (OpRec f) _) _ |- _] => invcs H
    end.
    match goal with [H:unary_op_type (OpRec _) _ _ |- _] => invcs H end.
    assert (eqf:τ₁ = τ₁0) by (apply rtype_fequal; simpl in H; congruence).
    subst τ₁. clear H H8.
    invcs H7.
    match goal with
    | [H:nnrc_core_type _ _ (NNRCBinop OpBagNth _ _) _ |- _] => invcs H
    end.
    match goal with [H:binary_op_type OpBagNth _ _ _ |- _] => invcs H end.
    match goal with [H:nnrc_core_type _ _ (NNRCVar t) _ |- _] => invcs H end.
    assert (eql:τ = τl0) by (apply rtype_fequal; exact H). subst τl0.
    assert (eqt:τ = Rec κ τl pfl).
    { simpl in H2.
      match type of H2 with (if ?q then _ else _) = _ =>
        destruct q as [_|neq']; [ |elim neq'; reflexivity] end.
      assert (e:Coll (Rec κ τl pfl) = Coll τ) by congruence.
      apply (f_equal (@proj1_sig _ _)) in e. symmetry. apply rtype_fequal.
      injection e as e. exact e. }
    subst τ. clear H H2 H5 H7 H10.
    invcs H9.
    match goal with [H:unary_op_type (OpDot _) _ _ |- _] => invcs H end.
    assert (eqr:Rec κ τl pfl = Rec k1 τ' pf2).
    { invcs H5.
      match goal with [H:lookup _ ((xl,_)::_) xl = Some _ |- _] =>
        simpl in H;
          match type of H with (if ?q then _ else _) = _ =>
            destruct q as [_|neq']; [ |elim neq'; reflexivity] end; congruence
      end. }
    apply Rec_inv in eqr. destruct eqr. subst.
    clear H5.
    assert (tyc':nnrc_core_type τcenv ((t, Coll (Rec κ τl pfl))::τenv)
                                (nnrc_to_nnrc_base c) Bool).
    { eapply group_lookup_type_free_vars; [ |exact tyc].
      apply group_lookup_skip; exact gfree. }
    split.
    { unfold nnrc_type; simpl.
      eapply type_cNNRCLet.
      - eapply type_cNNRCBinop; [ |exact tys|exact H4].
        eapply type_OpBagLookup; exact H0.
      - eapply type_cNNRCIf;
          [ |exact tyc'|apply type_cNNRCConst; simpl; repeat constructor].
        eapply type_cNNRCBinop.
        + apply type_OpLt.
        + apply type_cNNRCConst; simpl; repeat constructor.
        + eapply type_cNNRCUnop; [apply type_OpCount| ].
          apply type_cNNRCVar. simpl.
          match goal with |- (if ?q then _ else _) = _ =>
            destruct q as [_|neq']; [reflexivity|elim neq'; reflexivity] end. }
    intros cenv env bc be.
    destruct (typed_nnrc_core_yields_typed_data _ _ _ _ bc be H4)
      as [dv [evv dtv]].
    destruct (typed_nnrc_core_yields_typed_data _ _ _ _ bc be tys)
      as [ds [evs dts]].
    invcs dts. group_lookup_coll.
    rename dl into l.
    match goal with [F:Forall _ l |- _] => rename F into lty end.
    assert (er':r = Rec κ τl pfl) by (apply rtype_fequal; exact H).
    subst r. clear H.
    assert (rows:forall d, In d l ->
              exists r z, d = drec r /\ NoDup (domain r) /\ edot r k = Some z).
    { intros d inn.
      pose proof lty as lty'. rewrite Forall_forall in lty'.
      pose proof (lty' d inn) as dtd.
      destruct (typed_record_has_field H0 dtd) as [r [z [? evz]]]. subst d.
      exists r, z. split; [reflexivity|split; [ |exact evz]].
      pose proof (data_type_normalized _ _ dtd) as nd. inversion nd; subst.
      apply is_list_sorted_NoDup_strlt; assumption. }
    assert (fields:forall d, In d l -> exists z, group_lookup_field k d = Some z).
    { intros d inn.
      destruct (rows d inn) as [rr [z [? [_ ?]]]]; subst d; simpl; eauto. }
    destruct (group_lookup_groups p k l rows) as [groups [eqgroups ingroups]].
    destruct (group_lookup_bag k l dv fields) as [G0 [look0 inG0]].
    assert (test:forall G, (forall d, In d G -> In d l) ->
               exists b, nnrc_core_eval brand_relation_brands cenv
                                        ((t,dcoll G)::env) (nnrc_to_nnrc_base c)
                         = Some (dbool b)).
    { intros G sub.
      assert (bG:bindings_type ((t,dcoll G)::env)
                               ((t, Coll (Rec κ τl pfl))::τenv)).
      { constructor; [ |exact be]. split; [reflexivity| ]. simpl.
        apply dtcoll. rewrite Forall_forall. intros d inn.
        pose proof lty as lty'. rewrite Forall_forall in lty'. apply lty'; auto. }
      destruct (typed_nnrc_core_yields_typed_data _ _ _ _ bc bG tyc')
        as [b [evb dtb]].
      apply data_type_Bool_inv in dtb. destruct dtb as [bb ?]; subst b. eauto. }
    match goal with
    | |- nnrc_eval _ (NNRCBinop OpContains _
                        (NNRCUnop OpFlatten (NNRCFor _ _ ?bd))) = _ =>
      set (body := bd)
    end.
    assert (bodyev:forall x G d,
               In d l -> group_lookup_field k d = Some x ->
               bag_lookup k l x = Some G ->
               forall b,
                 nnrc_core_eval brand_relation_brands cenv ((t,dcoll G)::env)
                                (nnrc_to_nnrc_base c) = Some (dbool b) ->
                 nnrc_core_eval brand_relation_brands cenv
                                ((g, group_lookup_group p k x G)::env)
                                (nnrc_to_nnrc_base body)
                 = Some (dcoll (if b then drec ((f,x)::nil)::nil else nil))).
    { intros x G d inn fd lk b evb.
      destruct (group_lookup_bag k l x fields) as [G' [lk' inG']].
      rewrite lk in lk'; injection lk' as ?; subst G'.
      assert (ind:In d G) by (apply inG'; auto).
      destruct G as [|d0 G]; [destruct ind| ].
      destruct (proj1 (inG' d0) (or_introl eq_refl)) as [_ fd0].
      destruct d0 as [ | | | | | |r0| | | | ]; try discriminate fd0.
      unfold body; simpl nnrc_to_nnrc_base; cbn [nnrc_core_eval].
      unfold group_lookup_group at 1.
      cbn [lookup].
      repeat match goal with
             | |- context [if ?q then _ else _] =>
               match q with
               | ?a == ?a => let ne := fresh in
                             destruct q as [_|ne]; [ |elim ne; reflexivity]
               | equiv_dec ?a ?a => let ne := fresh in
                                    destruct q as [_|ne]; [ |elim ne; reflexivity]
               end
             end.
      cbn [olift unary_op_eval]. rewrite group_lookup_edot. cbn [olift].
      rewrite (nnrc_core_eval_lookup_equiv_on
                 cenv
                 ((t, dcoll (drec r0 :: G))
                    :: (g, group_lookup_group p k x (drec r0 :: G)) :: env)
                 ((t, dcoll (drec r0 :: G)) :: env))
        by (apply group_lookup_skip; exact gfree).
      rewrite evb.
      destruct b; [ |reflexivity].
      change (normalize_data brand_relation_brands (dnat 0)) with (dnat 0).
      cbn [olift2 binary_op_eval].
      cbn.
      simpl in fd0. rewrite fd0. reflexivity. }
    unfold nnrc_eval.
    Opaque nnrc_group_by.
    cbn [nnrc_to_nnrc_base group_lookup_test].
    unfold group_lookup_test. cbn [nnrc_to_nnrc_base].
    set (bb := nnrc_to_nnrc_base body) in *.
    cbn [nnrc_core_eval].
    rewrite (nnrc_group_by_correct cenv env p (k::nil) (nnrc_to_nnrc_base s) l evs).
    rewrite eqgroups, evs, evv.
    cbn [lift olift].
    set (F := fun gd => nnrc_core_eval brand_relation_brands cenv ((g,gd)::env) bb).
    assert (bodyall:forall gd, In gd groups -> exists z, F gd = Some (dcoll z)).
    { intros gd inn. apply ingroups in inn.
      destruct inn as [d [x [G [inn [fd [lk ?]]]]]]; subst gd.
      destruct (group_lookup_bag k l x fields) as [G' [lk' inG']].
      rewrite lk in lk'; injection lk' as ?; subst G'.
      destruct (test G) as [b evb]; [intros d' ind'; apply inG'; exact ind'| ].
      unfold F. rewrite (bodyev x G d inn fd lk b evb). eauto. }
    destruct (group_lookup_flatten F groups bodyall) as [ls [L [eql [eqf inL]]]].
    match goal with
    | |- context [lift_map ?fn groups] => change (lift_map fn groups) with (lift_map F groups)
    end.
    rewrite eql. cbn [lift olift unary_op_eval].
    cbn [lift_oncoll]. rewrite eqf. cbn [lift olift olift2].
    assert (member:In (drec ((f,dv)::nil)) L <->
                   G0 <> nil /\
                   nnrc_core_eval brand_relation_brands cenv ((t,dcoll G0)::env)
                                  (nnrc_to_nnrc_base c) = Some (dbool true)).
    { rewrite inL; split.
      - intros [gd [z [inn [eqz iny]]]].
        apply ingroups in inn.
        destruct inn as [d [x [G [inn [fd [lk ?]]]]]]; subst gd.
        destruct (group_lookup_bag k l x fields) as [G' [lk' inG']].
        rewrite lk in lk'; injection lk' as ?; subst G'.
        destruct (test G) as [b evb]; [intros d' ind'; apply inG'; exact ind'| ].
        unfold F in eqz. rewrite (bodyev x G d inn fd lk b evb) in eqz.
        injection eqz as ?; subst z.
        destruct b; [ |destruct iny].
        destruct iny as [e|[]]. injection e as ?; subst x.
        rewrite look0 in lk; injection lk as ?; subst G.
        split; [ |exact evb].
        intros e; subst G0.
        apply (proj2 (inG' d)); auto.
      - intros [ne evb].
        destruct G0 as [|d0 G0']; [elim ne; reflexivity| ].
        destruct (proj1 (inG0 d0) (or_introl eq_refl)) as [inn fd].
        exists (group_lookup_group p k dv (d0::G0')),
               (drec ((f,dv)::nil)::nil).
        split; [ |split].
        + apply ingroups. exists d0, dv, (d0::G0'); auto.
        + exact (bodyev dv (d0::G0') d0 inn fd look0 true evb).
        + left; reflexivity. }
    assert (look:binary_op_eval brand_relation_brands (OpBagLookup k) (dcoll l) dv
                 = Some (dcoll G0)).
    { unfold binary_op_eval; cbn [lift_oncoll]. rewrite look0; reflexivity. }
    rewrite look. cbn [olift2 olift lookup].
    match goal with
    | |- context [if ?q then Some (dcoll G0) else _] =>
      destruct q as [_|neq]; [ |elim neq; reflexivity]
    end.
    cbn [olift].
    unfold binary_op_eval at 1; cbn [lift_oncoll].
    destruct (test G0) as [b0 evb0]; [intros d' ind'; apply inG0; exact ind'| ].
    rewrite evb0 in *. cbn [ondcoll lift].
    change (normalize_data brand_relation_brands (dnat 0)) with (dnat 0).
    destruct G0 as [|d0 G0'].
    - destruct (in_dec data_eq_dec (drec ((f,dv)::nil)) L) as [i|ni].
      { apply member in i. destruct i as [ne _]. elim ne; reflexivity. }
      reflexivity.
    - replace (binary_op_eval brand_relation_brands OpLt (dnat 0)
                              (dnat (Z.of_nat (bcount (d0::G0')))))
        with (Some (dbool true)) by reflexivity.
      cbn [olift].
      destruct (in_dec data_eq_dec (drec ((f,dv)::nil)) L) as [i|ni].
      + apply member in i. destruct i as [_ e]. symmetry; exact e.
      + destruct b0; [ |reflexivity].
        elim ni. apply member. split; [discriminate|reflexivity].
  Qed.

  Lemma tcontains_group_lookup_fun_correctness (e:nnrc) :
    tnnrc_rewrites_to e (tcontains_group_lookup_fun e).
  Proof.
    unfold tcontains_group_lookup_fun.
    repeat (match goal with
            | |- context [match ?x with _ => _ end] => is_var x; destruct x
            end; cbv iota; try reflexivity).
    match goal with
    | |- tnnrc_rewrites_to _ (if ?b then _ else _) =>
      destruct b eqn:test; [ |reflexivity]
    end.
    repeat rewrite andb_true_iff in test.
    destruct test as [[[[[[[ef ep] eg] et] exl] ek] tg] fresh].
    apply String.eqb_eq in ef; apply String.eqb_eq in ep;
      apply String.eqb_eq in eg; apply String.eqb_eq in et;
      apply String.eqb_eq in exl; apply String.eqb_eq in ek; subst.
    apply negb_true_iff in tg; apply String.eqb_neq in tg.
    unfold group_lookup_fresh in fresh.
    apply andb_true_iff in fresh. destruct fresh as [gfree look].
    assert (nin:forall x l, negb (existsb (String.eqb x) l) = true -> ~ In x l).
    { intros x l n inn. apply negb_true_iff in n.
      assert (existsb (String.eqb x) l = true)
        by (apply existsb_exists; exists x; split;
            [exact inn|apply String.eqb_refl]).
      congruence. }
    apply nin in gfree.
    etransitivity.
    - apply tcontains_group_lookup_arrow; assumption.
    - apply tlet_inline_disjoint_arrow.
      intros x inb inf.
      rewrite forallb_forall in look.
      refine (nin _ _ (look x _) inf).
      simpl in inb. repeat rewrite app_nil_r in inb. exact inb.
  Qed.

  End correctness.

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
