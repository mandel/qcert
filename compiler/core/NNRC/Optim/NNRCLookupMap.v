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
Require Import OptimizerStep.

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

(** ** Correctness *)

Section TNNRCLookupMap.
  Local Open Scope nnrc_scope.
  Context {m:basic_model}.

  Transparent nnrc_type.
  Transparent nnrc_eval.
  Transparent nnrc_to_nnrc_base.

  Local Notation named g := (fun fe => if string_dec (fst fe) g then true else false).

  (** The field [g] of the value of a chain: the value of its only entry. *)
  Lemma rec_chain_fields_eval h cenv env r fs d :
    rec_chain_fields r = Some fs ->
    @nnrc_eval _ h cenv env r = Some d ->
    exists rr, d = drec rr
               /\ forall g,
                   (filter (named g) fs = nil -> edot rr g = None)
                   /\ (forall f ek, filter (named g) fs = (f, ek) :: nil ->
                                    exists dv, @nnrc_eval _ h cenv env ek = Some dv
                                               /\ edot rr g = Some dv).
  Proof.
    revert fs d; induction r; simpl; intros fs dr Hfs Hr; try discriminate.
    - destruct b; try discriminate.
      destruct (rec_chain_fields r1) as [fa| ] eqn:Hfa; try discriminate.
      destruct (rec_chain_fields r2) as [fb| ] eqn:Hfb; try discriminate.
      inversion Hfs; subst fs; clear Hfs.
      unfold nnrc_eval in Hr; simpl in Hr.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base r1))
        as [d1| ] eqn:H1; simpl in Hr; try discriminate.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base r2))
        as [d2| ] eqn:H2; simpl in Hr; try discriminate.
      destruct d1 as [ | | | | | |r1'| | | | ]; try discriminate.
      destruct d2 as [ | | | | | |r2'| | | | ]; try discriminate.
      inversion Hr; subst dr; clear Hr.
      destruct (IHr1 fa (drec r1') eq_refl) as [ra [Ea Ha]];
        [unfold nnrc_eval; exact H1| ].
      destruct (IHr2 fb (drec r2') eq_refl) as [rb [Eb Hb]];
        [unfold nnrc_eval; exact H2| ].
      inversion Ea; subst ra; inversion Eb; subst rb; clear Ea Eb.
      eexists; split; [reflexivity| ].
      intros g.
      assert (Happ: edot (rec_sort (r1' ++ r2')) g
                    = match edot r2' g with
                      | Some v => Some v
                      | None => edot r1' g
                      end).
      { unfold edot.
        rewrite assoc_lookupr_drec_sort.
        apply assoc_lookupr_app. }
      rewrite filter_app, Happ.
      destruct (Ha g) as [Ha0 Ha1]; destruct (Hb g) as [Hb0 Hb1].
      split.
      + intros E; apply app_eq_nil in E; destruct E as [Ea Eb].
        rewrite (Hb0 Eb); auto.
      + intros f ek E; apply app_eq_unit in E.
        destruct E as [[Ea Eb]|[Ea Eb]].
        * destruct (Hb1 _ _ Eb) as [dv [Hek Hdot]].
          exists dv; rewrite Hdot; auto.
        * destruct (Ha1 _ _ Ea) as [dv [Hek Hdot]].
          exists dv; rewrite (Hb0 Eb); auto.
    - destruct u; try discriminate.
      inversion Hfs; subst fs; clear Hfs.
      unfold nnrc_eval in Hr; simpl in Hr.
      destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base r))
        as [d1| ] eqn:H1; simpl in Hr; try discriminate.
      inversion Hr; subst dr; clear Hr.
      eexists; split; [reflexivity| ].
      intros g; simpl.
      destruct (string_dec s g) as [E|n]; split; try discriminate.
      + intros f ek Ef; inversion Ef; subst.
        exists d1; split; [unfold nnrc_eval; exact H1| ].
        unfold edot; simpl.
        destruct (string_eqdec f f) as [_|ne]; [reflexivity|elim ne; reflexivity].
      + intros _; unfold edot; simpl.
        destruct (string_eqdec g s) as [e|_]; [elim n; symmetry; exact e|reflexivity].
  Qed.

  (** The same on types: the type of the field [g] is the one of its only
      entry. *)
  Lemma rec_chain_fields_type τcenv τenv r fs σ :
    rec_chain_fields r = Some fs ->
    nnrc_type τcenv τenv r σ ->
    exists κ τr pf,
      σ = Rec κ τr pf
      /\ forall g,
        (filter (named g) fs = nil -> tdot τr g = None)
        /\ (forall f ek, filter (named g) fs = (f, ek) :: nil ->
                         exists τ, nnrc_type τcenv τenv ek τ /\ tdot τr g = Some τ).
  Proof.
    unfold nnrc_type.
    revert fs σ; induction r; simpl; intros fs σ Hfs Ht; try discriminate.
    - destruct b; try discriminate.
      destruct (rec_chain_fields r1) as [fa| ] eqn:Hfa; try discriminate.
      destruct (rec_chain_fields r2) as [fb| ] eqn:Hfb; try discriminate.
      inversion Hfs; subst fs; clear Hfs.
      inversion Ht; subst.
      match goal with
      | H: binary_op_type OpRecConcat _ _ _ |- _ => inversion H; clear H; subst
      end.
      match goal with
      | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base r1) _,
        H2: nnrc_core_type _ _ (nnrc_to_nnrc_base r2) _ |- _ =>
        destruct (IHr1 _ _ eq_refl H1) as [κa [τa [pfa [Ea Ha]]]];
          destruct (IHr2 _ _ eq_refl H2) as [κb [τb [pfb [Eb Hb]]]]
      end.
      apply Rec_inv in Ea; destruct Ea as [_ Ea].
      apply Rec_inv in Eb; destruct Eb as [_ Eb].
      subst.
      do 3 eexists; split; [reflexivity| ].
      intros g.
      match goal with
      | |- context [tdot (rec_concat_sort ?a ?b) g] =>
        assert (Happ: tdot (rec_concat_sort a b) g
                      = match tdot b g with
                        | Some v => Some v
                        | None => tdot a g
                        end)
      end.
      { unfold tdot, edot, rec_concat_sort.
        rewrite assoc_lookupr_drec_sort.
        apply assoc_lookupr_app. }
      rewrite filter_app, Happ.
      destruct (Ha g) as [Ha0 Ha1]; destruct (Hb g) as [Hb0 Hb1].
      split.
      + intros E; apply app_eq_nil in E; destruct E as [Ea Eb].
        rewrite (Hb0 Eb); auto.
      + intros f ek E; apply app_eq_unit in E.
        destruct E as [[Ea Eb]|[Ea Eb]].
        * destruct (Hb1 _ _ Eb) as [τ [Hek Hdot]].
          exists τ; rewrite Hdot; auto.
        * destruct (Ha1 _ _ Ea) as [τ [Hek Hdot]].
          exists τ; rewrite (Hb0 Eb); auto.
    - destruct u; try discriminate.
      inversion Hfs; subst fs; clear Hfs.
      inversion Ht; subst.
      match goal with
      | H: unary_op_type (OpRec _) _ _ |- _ => inversion H; clear H; subst
      end.
      do 3 eexists; split; [reflexivity| ].
      intros g; simpl.
      destruct (string_dec s g) as [E|n]; split; try discriminate.
      + intros f ek Ef; inversion Ef; subst.
        eexists; split; [eassumption| ].
        unfold tdot, edot; simpl.
        destruct (string_eqdec f f) as [_|ne]; [reflexivity|elim ne; reflexivity].
      + intros _; unfold tdot, edot; simpl.
        destruct (string_eqdec g s) as [e|_]; [elim n; symmetry; exact e|reflexivity].
  Qed.

  (** A lookup commutes with a map that copies the key. *)
  Lemma bag_lookup_map (g:data -> option data) (k k':string) (v:data) l :
    (forall d, In d l ->
               exists rr dv, g d = Some (drec rr) /\ edot rr k' = Some dv
                             /\ exists r, d = drec r /\ edot r k = Some dv) ->
    exists lm lf,
      lift_map g l = Some lm
      /\ bag_lookup k l v = Some lf
      /\ bag_lookup k' lm v = lift_map g lf.
  Proof.
    unfold bag_lookup.
    induction l as [|d l IHl]; simpl; intros Hall.
    - exists nil, nil; auto.
    - destruct (Hall d (or_introl eq_refl))
        as [rr [dv [Hg [Hk' [r [E Hk]]]]]]; subst d.
      destruct IHl as [lm [lf [Hm [Hf Heq]]]]; [auto| ].
      rewrite Hg, Hk, Hm, Hf; simpl.
      destruct (data_eq_dec dv v) as [?|?].
      + exists (drec rr :: lm), (drec r :: lf).
        split; [reflexivity|split; [reflexivity| ]].
        simpl; rewrite Hk'; simpl.
        destruct (data_eq_dec dv v); try contradiction.
        rewrite Heq, Hg.
        destruct (lift_map g lf) as [lx| ] eqn:Hx; simpl.
        * destruct (lift_filter _ lm); simpl in *; congruence.
        * destruct (lift_filter _ lm); simpl in *; congruence.
      + exists (drec rr :: lm), lf.
        split; [reflexivity|split; [reflexivity| ]].
        simpl; rewrite Hk'; simpl.
        destruct (data_eq_dec dv v); try contradiction.
        rewrite <- Heq.
        destruct (lift_filter _ lm); reflexivity.
  Qed.

  Lemma tlookup_over_map_arrow (k' k:string) (x:var) (s r v:nnrc) fs :
    rec_chain_fields r = Some fs ->
    filter (fun fe => if string_dec (fst fe) k' then true else false) fs
    = (k', NNRCUnop (OpDot k) (NNRCVar x)) :: nil ->
    tnnrc_rewrites_to (NNRCBinop (OpBagLookup k') (NNRCFor x s r) v)
                      (NNRCFor x (NNRCBinop (OpBagLookup k) s v) r).
  Proof.
    intros Hfs Hk' τcenv τenv τout Ht.
    unfold nnrc_type in Ht; simpl in Ht.
    inversion Ht; clear Ht; subst.
    match goal with
    | H: nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _ => inversion H; clear H; subst
    end.
    match goal with
    | H: binary_op_type (OpBagLookup k') _ _ _ |- _ => inversion H; clear H; subst
    end.
    match goal with
    | H: nnrc_core_type _ (_ :: _) (nnrc_to_nnrc_base r) _ |- _ => rename H into Tr
    end.
    match goal with
    | H: nnrc_core_type _ _ (nnrc_to_nnrc_base s) _ |- _ => rename H into Ts
    end.
    match goal with
    | H: nnrc_core_type _ _ (nnrc_to_nnrc_base v) _ |- _ => rename H into Tv
    end.
    match goal with
    | H: tdot ?τr k' = Some ?τv |- _ => rename H into Hdot; rename τr into τr0, τv into τk
    end.
    match type of Tr with
    | nnrc_core_type _ _ _ ?σ =>
      match goal with
      | pf: is_list_sorted _ (domain τr0) = true |- context [Rec ?κ τr0 _] =>
        assert (E: σ = Rec κ τr0 pf) by (apply rtype_fequal; simpl; congruence);
          rewrite E in Tr; clear E
      end
    end.
    (* the type of the field in the body is the one of its entry *)
    destruct (rec_chain_fields_type _ _ _ _ _ Hfs Tr) as [κ' [τr' [pf' [E Hfields]]]].
    apply Rec_inv in E; destruct E as [_ E]; subst.
    destruct (proj2 (Hfields k') _ _ Hk') as [τk' [Hxk Hdot']].
    assert (τk' = τk) by congruence; subst τk'.
    match type of Ts with
    | nnrc_core_type _ _ _ (Coll ?τ1) =>
      assert (Hτ1: exists κs τs pfs, τ1 = Rec κs τs pfs /\ tdot τs k = Some τk)
    end.
    { unfold nnrc_type in Hxk; simpl in Hxk; inversion Hxk; subst.
      match goal with
      | H: unary_op_type (OpDot _) _ _ |- _ => inversion H; clear H; subst
      end.
      match goal with
      | H: nnrc_core_type _ _ (NNRCVar _) _ |- _ => inversion H; clear H; subst
      end.
      match goal with
      | H: lookup _ _ x = Some _ |- _ => simpl in H; rename H into Hl
      end.
      unfold var in *; destruct (equiv_dec x x) as [_|n]; [ |elim n; reflexivity].
      inversion Hl; subst.
      do 3 eexists; split; [reflexivity|eassumption]. }
    destruct Hτ1 as [κs [τs [pfs [E Hks]]]]; subst.
    split.
    - unfold nnrc_type; simpl.
      econstructor; [ |exact Tr].
      econstructor; [eapply type_OpBagLookup; exact Hks|exact Ts|exact Tv].
    - intros cenv env Hcenv Henv.
      unfold nnrc_eval; simpl.
      destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Ts)
        as [ds [Es Ds]].
      destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tv)
        as [dv [Ev _]].
      destruct (data_type_Col_inv Ds) as [l El]; subst ds.
      rewrite Es, Ev; simpl.
      apply Col_inv in Ds; rewrite Forall_forall in Ds.
      destruct (bag_lookup_map
                  (fun d => nnrc_core_eval brand_relation_brands cenv ((x, d) :: env)
                                           (nnrc_to_nnrc_base r))
                  k k' dv l) as [lm [lf [Hm [Hf Heq]]]].
      { intros d Hd.
        assert (Henv': bindings_type ((x, d) :: env) ((x, Rec κs τs pfs) :: τenv))
          by (apply Forall2_cons;
              [split; [reflexivity|apply Ds; exact Hd]|exact Henv]).
        destruct (typed_nnrc_core_yields_typed_data cenv _ _ _ Hcenv Henv' Tr)
          as [dr [Er _]].
        destruct (rec_chain_fields_eval brand_relation_brands cenv ((x, d) :: env)
                                        r fs dr Hfs) as [rr [E Hrr]];
          [unfold nnrc_eval; exact Er| ].
        subst dr.
        destruct (proj2 (Hrr k') _ _ Hk') as [dk [Ek Hrk]].
        exists rr, dk; split; [exact Er|split; [exact Hrk| ]].
        unfold nnrc_eval in Ek; simpl in Ek.
        unfold var in *; destruct (equiv_dec x x) as [_|n]; [ |elim n; reflexivity].
        simpl in Ek; destruct d as [ | | | | | |rd| | | | ]; try discriminate.
        exists rd; split; [reflexivity|exact Ek]. }
      rewrite Hm, Hf; simpl; rewrite Heq; reflexivity.
  Qed.

  Lemma tlookup_over_map_fun_correctness (e:nnrc) :
    tnnrc_rewrites_to e (tlookup_over_map_fun e).
  Proof.
    destruct e as [ | | |b e1 v| | | | | | ]; try reflexivity.
    destruct b; try reflexivity.
    match goal with
    | |- context [NNRCBinop (OpBagLookup ?f) _ _] => rename f into k'
    end.
    destruct e1 as [ | | | | | |x s r| | | ]; try reflexivity.
    unfold tlookup_over_map_fun.
    destruct (rec_chain_fields r) as [fs| ] eqn:Hfs; try reflexivity.
    destruct (filter (fun fe => if string_dec (fst fe) k' then true else false) fs)
      as [|[g ek] [| ? ?]] eqn:Hk'; try reflexivity.
    - destruct ek as [ | | | |u ek| | | | | ]; try reflexivity.
      destruct u; try reflexivity.
      destruct ek as [ |y| | | | | | | | ]; try reflexivity.
      destruct (string_dec y x) as [E|_]; try reflexivity; subst y.
      assert (Hg: In (g, NNRCUnop (OpDot s0) (NNRCVar x))
                     (filter (fun fe => if string_dec (fst fe) k' then true else false)
                             fs))
        by (rewrite Hk'; simpl; auto).
      apply filter_In in Hg; destruct Hg as [_ Hg]; simpl in Hg.
      destruct (string_dec g k'); try discriminate; subst g.
      apply (tlookup_over_map_arrow k' s0 x s r v fs); trivial.
    - destruct ek as [ | | | |u ek| | | | | ]; try reflexivity.
      destruct u; try reflexivity.
      destruct ek; reflexivity.
  Qed.

End TNNRCLookupMap.

(** ** The optimizer step *)

Definition tlookup_over_map_step {fruntime:foreign_runtime}
  := mkOptimizerStep
       "lookup/map" (* name *)
       "Look up a key copied by a map in the collection mapped over" (* description *)
       "tlookup_over_map_fun" (* lemma name *)
       tlookup_over_map_fun (* lemma *).

Definition tlookup_over_map_step_correct {model:basic_model}
  := mkOptimizerStepModel tlookup_over_map_step tlookup_over_map_fun_correctness.
