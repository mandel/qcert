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

(** A flattened loop whose body tests, below lets and other guards, that a
    field of the element equals a value computed outside of the loop: the
    loop is over the elements that a lookup finds.

    The field can be a value or NULL (a left or a right value). The test is
    then an either on the field, whose right branch is the empty bag, and
    below it an equality between the contents of two such values. *)

Require Import String.
Require Import List.
Require Import BinInt.
Require Import EquivDec.
Require Import Lia.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import NNRCRewriteUtil.
Require Import NNRCRewrite.
Require Import TNNRCRewrite.

Section NNRCGuardLookup.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** What is known of a value computed between the loop and the test: it is
        a field of the element, or the content of a field of the element that
        is a left value. *)
    Inductive guard_info : Set :=
    | GuardField : string -> guard_info
    | GuardContent : string -> guard_info
    | GuardUnknown : guard_info.

    (** The variables bound between the loop and the current expression,
        innermost first. *)
    Definition guard_scope := list (var * guard_info).

    (** What is known of [e], when the fields [lefts] of the element [y] are
        known to be left values. *)
    Fixpoint guard_column (y:var) (sc:guard_scope) (lefts:list string) (e:nnrc) : guard_info :=
      match e with
      | NNRCUnop (OpDot s) (NNRCVar x) => if string_dec x y then GuardField s else GuardUnknown
      | NNRCVar x =>
        match lookup string_dec sc x with
        | Some i => i
        | None => GuardUnknown
        end
      | NNRCEither e0 xl (NNRCVar xl') xr (NNRCVar xr') =>
        if string_dec xl xl'
        then if string_dec xr xr'
             then match guard_column y sc lefts e0 with
                  | GuardField s =>
                    if in_dec string_dec s lefts then GuardContent s else GuardUnknown
                  | _ => GuardUnknown
                  end
             else GuardUnknown
        else GuardUnknown
      | _ => GuardUnknown
      end.

    (** What is known of the content of a left value, and the fields known to
        be left values once it is one. *)
    Definition guard_left_info (i:guard_info) : guard_info :=
      match i with
      | GuardField s => GuardContent s
      | _ => GuardUnknown
      end.

    Definition guard_left_fields (i:guard_info) (lefts:list string) : list string :=
      match i with
      | GuardField s => s :: lefts
      | _ => lefts
      end.

    Definition guard_empty (e:nnrc) : bool :=
      match e with
      | NNRCConst (dcoll nil) => true
      | _ => false
      end.

    (** No free variable of [e] is the element or bound below the loop. *)
    Definition guard_outer (y:var) (sc:guard_scope) (e:nnrc) : bool :=
      forallb (fun x => if in_dec string_dec x (y :: map fst sc) then false else true)
              (nnrc_free_vars e).

    (** The field and the value looked up for the equality of [e1] and [e2]:
        [e1] is the field, or the content of the field when it is a left
        value.

        [e2] has to be computed outside of the loop. When it is the content of
        a left value [e] that is computed outside of the loop, [e] itself is
        not a possible key: see [guard_key_needs_type]. *)
    Definition guard_key (y:var) (sc:guard_scope) (lefts:list string) (e1 e2:nnrc)
      : option (string * nnrc) :=
      if guard_outer y sc e2
      then
        match guard_column y sc lefts e1 with
        | GuardField s => Some (s, e2)
        | GuardContent s => Some (s, NNRCUnop OpLeft e2)
        | GuardUnknown => None
        end
      else None.

    (** The same for a condition, in the two orientations. *)
    Definition guard_cond_key (y:var) (sc:guard_scope) (lefts:list string) (c:nnrc)
      : option (string * nnrc) :=
      match c with
      | NNRCBinop OpEqual e1 e2 =>
        match guard_key y sc lefts e1 e2 with
        | Some k => Some k
        | None => guard_key y sc lefts e2 e1
        end
      | _ => None
      end.

    (** A key without a free variable is the same for every run of the loop. *)
    Definition guard_closed (k:nnrc) : bool :=
      match nnrc_free_vars k with
      | nil => true
      | _ => false
      end.

    (** An equality found going down the lets and the guards of [b]: the
        field, the value to look up, and [b] without the test.

        It is the first one whose key has a free variable, and the first one
        if there is none. Such a key can change when the loop is run again,
        as the key of a join does: it has to be looked up in the collection
        itself, which is indexed once, and not in the result of the lookup of
        a constant, which is a new collection each time.

        The guards are the ifs and the eithers with an empty branch, on either
        side. The condition of an if gives a key only when its else branch is
        the empty one: otherwise the equality holds in the branch that is
        empty. *)
    Fixpoint guard_walk (y:var) (sc:guard_scope) (lefts:list string) (b:nnrc)
      : option (string * nnrc * nnrc) :=
      match b with
      | NNRCLet x e b1 =>
        if string_dec x y then None
        else
          match guard_walk y ((x, guard_column y sc lefts e)::sc) lefts b1 with
          | Some (s, k, b1') => Some (s, k, NNRCLet x e b1')
          | None => None
          end
      | NNRCIf c b1 b2 =>
        if guard_empty b2
        then
          match guard_cond_key y sc lefts c with
          | Some (s, k) =>
            if guard_closed k
            then
              match guard_walk y sc lefts b1 with
              | Some (s', k', b1') =>
                if guard_closed k'
                then Some (s, k, b1)
                else Some (s', k', NNRCIf c b1' b2)
              | None => Some (s, k, b1)
              end
            else Some (s, k, b1)
          | None =>
            match guard_walk y sc lefts b1 with
            | Some (s, k, b1') => Some (s, k, NNRCIf c b1' b2)
            | None => None
            end
          end
        else if guard_empty b1
        then
          match guard_walk y sc lefts b2 with
          | Some (s, k, b2') => Some (s, k, NNRCIf c b1 b2')
          | None => None
          end
        else None
      | NNRCEither e xl b1 xr b2 =>
        if guard_empty b2
        then
          if string_dec xl y then None
          else
            match guard_walk y ((xl, guard_left_info (guard_column y sc lefts e))::sc)
                             (guard_left_fields (guard_column y sc lefts e) lefts) b1 with
            | Some (s, k, b1') => Some (s, k, NNRCEither e xl b1' xr b2)
            | None => None
            end
        else if guard_empty b1
        then
          if string_dec xr y then None
          else
            match guard_walk y ((xr, GuardUnknown)::sc) lefts b2 with
            | Some (s, k, b2') => Some (s, k, NNRCEither e xl b1 xr b2')
            | None => None
            end
        else None
      | _ => None
      end.

    (** The lookup of [k] on the field [s] of [t]. The lookups of a constant
        that [t] already does stay above it when [k] is not a constant: the
        collection below them is then indexed once on [s], for the same reason
        as in [guard_walk]. *)
    Fixpoint guard_lookup_under (s:string) (k:nnrc) (t:nnrc) : nnrc :=
      match t with
      | NNRCBinop (OpBagLookup c) t' kc =>
        if guard_closed kc && negb (guard_closed k)
        then NNRCBinop (OpBagLookup c) (guard_lookup_under s k t') kc
        else NNRCBinop (OpBagLookup s) t k
      | _ => NNRCBinop (OpBagLookup s) t k
      end.

    Definition tfor_guard_lookup_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCUnop OpFlatten (NNRCFor y b e1) =>
        match guard_walk y nil nil e1 with
        | Some (s, k, e1') =>
          NNRCUnop OpFlatten (NNRCFor y (guard_lookup_under s k b) e1')
        | None => e
        end
      | _ => e
      end.

    (** The ways to find an equality in an if: its condition, or an equality
        below the branch that is not empty. *)
    Lemma guard_walk_if_cases (y:var) (sc:guard_scope) lefts c b1 b2 s k b' :
      guard_walk y sc lefts (NNRCIf c b1 b2) = Some (s, k, b') ->
      (guard_empty b2 = true
       /\ ((guard_cond_key y sc lefts c = Some (s, k) /\ b' = b1)
           \/ exists b1', guard_walk y sc lefts b1 = Some (s, k, b1') /\ b' = NNRCIf c b1' b2))
      \/ (guard_empty b1 = true
          /\ exists b2', guard_walk y sc lefts b2 = Some (s, k, b2') /\ b' = NNRCIf c b1 b2').
    Proof.
      simpl; intros H.
      destruct (guard_empty b2).
      2: { right.
           destruct (guard_empty b1); try discriminate; split; trivial.
           destruct (guard_walk y sc lefts b2) as [[[s2 k2] b2']| ]; try discriminate.
           inversion H; subst; eauto. }
      left; split; trivial.
      destruct (guard_cond_key y sc lefts c) as [[s1 k1]| ];
        destruct (guard_walk y sc lefts b1) as [[[s2 k2] b1']| ];
        try discriminate;
        repeat match type of H with
               | context [guard_closed ?a] => destruct (guard_closed a)
               end;
        inversion H; subst; eauto.
    Qed.

    (** ** Size *)

    Lemma guard_empty_const e :
      guard_empty e = true -> e = NNRCConst (dcoll nil).
    Proof.
      destruct e; try discriminate.
      destruct d; try discriminate.
      destruct l; try discriminate.
      reflexivity.
    Qed.

    Lemma guard_key_size (y:var) (sc:guard_scope) lefts e1 e2 s k :
      guard_key y sc lefts e1 e2 = Some (s, k) ->
      nnrc_size k <= nnrc_size e1 + nnrc_size e2.
    Proof.
      unfold guard_key; intros H.
      pose proof (nnrc_size_nzero e1).
      destruct (guard_outer y sc e2); try discriminate.
      destruct (guard_column y sc lefts e1); try discriminate;
        inversion H; subst; simpl; lia.
    Qed.

    Lemma guard_cond_key_size (y:var) (sc:guard_scope) lefts c s k :
      guard_cond_key y sc lefts c = Some (s, k) ->
      nnrc_size k < nnrc_size c.
    Proof.
      unfold guard_cond_key; intros H.
      destruct c; try discriminate.
      destruct b; try discriminate.
      destruct (guard_key y sc lefts c1 c2) as [[s' k']| ] eqn:Hk.
      - inversion H; subst; apply guard_key_size in Hk; simpl; lia.
      - apply guard_key_size in H; simpl; lia.
    Qed.

    Lemma guard_walk_size (y:var) b : forall sc lefts s k b',
      guard_walk y sc lefts b = Some (s, k, b') ->
      nnrc_size k + nnrc_size b' + 1 < nnrc_size b.
    Proof.
      induction b; intros sc lefts fld k b' H; simpl in H; try discriminate.
      - destruct (string_dec v y); try discriminate.
        destruct (guard_walk y _ lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
        inversion H; subst; apply IHb2 in Hw; simpl; lia.
      - destruct (guard_walk_if_cases y sc lefts b1 b2 b3 fld k b' H)
          as [[He [[Hk Hb]|[b'' [Hw Hb]]]]|[He [b'' [Hw Hb]]]];
          apply guard_empty_const in He; subst.
        + apply guard_cond_key_size in Hk; simpl; lia.
        + apply IHb2 in Hw; simpl; lia.
        + apply IHb3 in Hw; simpl; lia.
      - destruct (guard_empty b3).
        + destruct (string_dec v y); try discriminate.
          destruct (guard_walk y _ _ b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst; apply IHb2 in Hw; simpl; lia.
        + destruct (guard_empty b2); try discriminate.
          destruct (string_dec v0 y); try discriminate.
          destruct (guard_walk y _ _ b3) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst; apply IHb3 in Hw; simpl; lia.
    Qed.

    (** The rewrite decreases the size whenever it applies, so that the
        optimizer keeps it. *)
    Lemma guard_lookup_under_size s k t :
      nnrc_size (guard_lookup_under s k t) = nnrc_size (NNRCBinop (OpBagLookup s) t k).
    Proof.
      induction t; try reflexivity.
      destruct b; try reflexivity.
      simpl; destruct (guard_closed t2 && negb (guard_closed k)); try reflexivity.
      simpl in *; rewrite IHt1; lia.
    Qed.

    Lemma tfor_guard_lookup_fun_size e :
      tfor_guard_lookup_fun e = e \/ nnrc_size (tfor_guard_lookup_fun e) < nnrc_size e.
    Proof.
      destruct e; auto.
      destruct u; auto.
      destruct e; auto.
      unfold tfor_guard_lookup_fun.
      destruct (guard_walk v nil nil e2) as [[[s k] b']| ] eqn:Hw; auto.
      right; apply guard_walk_size in Hw; simpl.
      rewrite guard_lookup_under_size; simpl; lia.
    Qed.

    (** ** Evaluation *)

    Definition data_field (s:string) (d:data) : option data :=
      match d with
      | drec r => edot r s
      | _ => None
      end.

    Lemma lookup_test_data_field s v d :
      lookup_test s v d
      = lift (fun x => if data_eq_dec x v then true else false) (data_field s d).
    Proof.
      destruct d; reflexivity.
    Qed.

    (** What is known, for the element [d] and the value [w]. *)
    Definition info_holds (i:guard_info) (d w:data) : Prop :=
      match i with
      | GuardField s => data_field s d = Some w
      | GuardContent s => data_field s d = Some (dleft w)
      | GuardUnknown => True
      end.

    Definition scope_holds (sc:guard_scope) (env:bindings) (d:data) : Prop :=
      forall x i w, lookup string_dec sc x = Some i ->
                    lookup equiv_dec env x = Some w ->
                    info_holds i d w.

    Definition lefts_hold (lefts:list string) (d:data) : Prop :=
      forall s, In s lefts -> exists w, data_field s d = Some (dleft w).

    Lemma scope_holds_cons sc env d x i w :
      scope_holds sc env d ->
      info_holds i d w ->
      scope_holds ((x,i)::sc) ((x,w)::env) d.
    Proof.
      intros Hsc Hi z j u; simpl.
      destruct (string_dec z x); destruct (equiv_dec z x);
        unfold Equivalence.equiv, complement in *; try congruence.
      apply Hsc.
    Qed.

    Lemma guard_column_holds h cenv (y:var) (sc:guard_scope) lefts env d e : forall w,
      scope_holds sc env d ->
      lefts_hold lefts d ->
      lookup equiv_dec env y = Some d ->
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e) = Some w ->
      info_holds (guard_column y sc lefts e) d w.
    Proof.
      induction e; intros w Hsc Hlefts Hy Ew; try exact I.
      - simpl in *.
        destruct (lookup string_dec sc v) as [i| ] eqn:Hl; [ |exact I].
        eapply Hsc; eauto.
      - destruct u; try exact I.
        destruct e; try exact I.
        simpl in *.
        destruct (string_dec v y); [subst v|exact I].
        rewrite Hy in Ew; exact Ew.
      - destruct e2 as [ |xl'| | | | | | | | ]; try exact I.
        destruct e3 as [ |xr'| | | | | | | | ]; try exact I.
        simpl.
        destruct (string_dec v xl'); [subst xl'|exact I].
        destruct (string_dec v0 xr'); [subst xr'|exact I].
        destruct (guard_column y sc lefts e1) as [s| | ]; try exact I.
        destruct (in_dec string_dec s lefts) as [Hin| ]; [ |exact I].
        destruct (Hlefts _ Hin) as [w0 Hw0].
        simpl in Ew.
        destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)) as [d0| ]; try discriminate.
        specialize (IHe1 d0 Hsc Hlefts Hy eq_refl); simpl in IHe1.
        simpl; rewrite Hw0 in *; inversion IHe1; subst d0.
        match type of Ew with (if ?c then _ else _) = _ => destruct c; congruence end.
    Qed.

    (** What is known in the left branch of an either. *)
    Lemma guard_left_info_holds i d w :
      info_holds i d (dleft w) -> info_holds (guard_left_info i) d w.
    Proof.
      destruct i; simpl; auto.
    Qed.

    Lemma guard_left_fields_hold i lefts d w :
      info_holds i d (dleft w) ->
      lefts_hold lefts d ->
      lefts_hold (guard_left_fields i lefts) d.
    Proof.
      destruct i; simpl; auto.
      intros Hw Hlefts s0 [Hs|Hs]; [subst|apply Hlefts; exact Hs].
      exists w; exact Hw.
    Qed.

    Lemma guard_outer_not_in (y:var) (sc:guard_scope) e x :
      guard_outer y sc e = true ->
      In x (y :: map fst sc) -> ~ In x (nnrc_free_vars e).
    Proof.
      unfold guard_outer; intros H Hin Hx.
      rewrite forallb_forall in H; specialize (H x Hx).
      destruct (in_dec string_dec x (y :: map fst sc)); [discriminate|contradiction].
    Qed.

    Lemma eval_not_free_app h cenv (l env:bindings) e :
      (forall x, In x (map fst l) -> ~ In x (nnrc_free_vars e)) ->
      @nnrc_core_eval _ h cenv (l ++ env) (nnrc_to_nnrc_base e)
      = @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e).
    Proof.
      induction l as [|[x d] l IHl]; simpl; intros H; trivial.
      rewrite for_eval_not_free by auto.
      apply IHl; auto.
    Qed.

    Lemma guard_outer_eval h cenv (y:var) (sc:guard_scope) (l env:bindings) d e :
      map fst l = map fst sc ->
      guard_outer y sc e = true ->
      @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e)
      = @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base e).
    Proof.
      intros Hl Ho.
      rewrite eval_not_free_app.
      - apply for_eval_not_free.
        apply (guard_outer_not_in y sc); simpl; auto.
      - intros x Hx; apply (guard_outer_not_in y sc); trivial.
        rewrite Hl in Hx; simpl; auto.
    Qed.

    Lemma lookup_app_nin {A} (l env:list (var*A)) (y:var) d :
      ~ In y (map fst l) ->
      lookup equiv_dec (l ++ (y,d)::env) y = Some d.
    Proof.
      induction l as [|[x w] l IHl]; simpl; intros H.
      - destruct (equiv_dec y y); unfold Equivalence.equiv, complement in *; congruence.
      - destruct (equiv_dec y x); unfold Equivalence.equiv in *;
          [subst; tauto|apply IHl; tauto].
    Qed.

    Lemma lookup_app_scope {A} (sc:guard_scope) (l env:list (var*A)) (y:var) d :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      lookup equiv_dec (l ++ (y,d)::env) y = Some d.
    Proof.
      intros Hl Hy; apply lookup_app_nin; rewrite Hl; exact Hy.
    Qed.

    Lemma guard_key_eval h cenv (y:var) (sc:guard_scope) lefts (l env:bindings) d e1 e2 s k kv c d1 d2 :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_holds sc (l ++ (y,d)::env) d ->
      lefts_hold lefts d ->
      guard_key y sc lefts e1 e2 = Some (s, k) ->
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base k) = Some kv ->
      lookup_test s kv d = Some c ->
      @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e1) = Some d1 ->
      @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e2) = Some d2 ->
      d1 = d2 <-> c = true.
    Proof.
      intros Hl Hy Hsc Hlefts Hk Hkv Hc E1 E2.
      pose proof (guard_column_holds h cenv y sc lefts _ d e1 d1 Hsc Hlefts
                    (lookup_app_scope _ _ _ _ _ Hl Hy) E1) as Hi.
      rewrite lookup_test_data_field in Hc.
      unfold guard_key in Hk.
      destruct (guard_outer y sc e2) eqn:Ho; try discriminate.
      rewrite (guard_outer_eval h cenv y sc l env d e2 Hl Ho) in E2.
      destruct (guard_column y sc lefts e1); try discriminate;
        inversion Hk; subst; simpl in Hi; rewrite Hi in Hc; simpl in Hc.
      - rewrite E2 in Hkv; inversion Hkv; subst.
        destruct (data_eq_dec d1 kv); inversion Hc; split; intros; congruence.
      - simpl in Hkv; rewrite E2 in Hkv; simpl in Hkv; inversion Hkv; subst.
        simpl in Hc.
        destruct (data_eq_dec d1 d2); inversion Hc; split; intros; congruence.
    Qed.

    Lemma guard_cond_key_eval h cenv (y:var) (sc:guard_scope) lefts (l env:bindings) d e s k kv c r :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_holds sc (l ++ (y,d)::env) d ->
      lefts_hold lefts d ->
      guard_cond_key y sc lefts e = Some (s, k) ->
      @nnrc_core_eval _ h cenv env (nnrc_to_nnrc_base k) = Some kv ->
      lookup_test s kv d = Some c ->
      @nnrc_core_eval _ h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e) = Some r ->
      r = dbool c.
    Proof.
      intros Hl Hy Hsc Hlefts Hk Hkv Hc Er.
      unfold guard_cond_key in Hk.
      destruct e as [ | | |o e1 e2| | | | | | ]; try discriminate.
      destruct o; try discriminate.
      simpl in Er.
      destruct (nnrc_core_eval h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e1)) as [d1| ] eqn:E1;
        try discriminate.
      destruct (nnrc_core_eval h cenv (l ++ (y,d)::env) (nnrc_to_nnrc_base e2)) as [d2| ] eqn:E2;
        try discriminate.
      simpl in Er; unfold unbdata in Er.
      assert (E: d1 = d2 <-> c = true).
      { destruct (guard_key y sc lefts e1 e2) as [[s1 k1]| ] eqn:Hk1.
        - inversion Hk; subst.
          exact (guard_key_eval h cenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hy Hsc Hlefts Hk1 Hkv Hc E1 E2).
        - pose proof (guard_key_eval h cenv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hy Hsc Hlefts Hk Hkv Hc E2 E1) as [Ha Hb].
          split; intros; [apply Ha|symmetry; apply Hb]; congruence. }
      destruct E as [Ha Hb].
      destruct (data_eq_dec d1 d2); destruct c; try congruence.
      - specialize (Ha e); discriminate.
      - specialize (Hb eq_refl); contradiction.
    Qed.
  End rewrite.

  (** ** Typing *)
  Section typing.
    Context {m:basic_model}.

    Definition type_field (s:string) (τ₁ σ:rtype) : Prop :=
      exists κ τr pf, τ₁ = Rec κ τr pf /\ tdot τr s = Some σ.

    Definition info_types (i:guard_info) (τ₁ σ:rtype) : Prop :=
      match i with
      | GuardField s => type_field s τ₁ σ
      | GuardContent s => exists σr, type_field s τ₁ (Either σ σr)
      | GuardUnknown => True
      end.

    Definition scope_types (sc:guard_scope) (τenv:tbindings) (τ₁:rtype) : Prop :=
      forall x i σ, lookup string_dec sc x = Some i ->
                    lookup equiv_dec τenv x = Some σ ->
                    info_types i τ₁ σ.

    Lemma scope_types_cons sc τenv τ₁ x i σ :
      scope_types sc τenv τ₁ ->
      info_types i τ₁ σ ->
      scope_types ((x,i)::sc) ((x,σ)::τenv) τ₁.
    Proof.
      intros Hsc Hi z j ρ; simpl.
      destruct (string_dec z x); destruct (equiv_dec z x);
        unfold Equivalence.equiv, complement in *; try congruence.
      apply Hsc.
    Qed.

    Lemma guard_column_type τcenv (y:var) (sc:guard_scope) lefts τenv τ₁ e : forall σ,
      scope_types sc τenv τ₁ ->
      lookup equiv_dec τenv y = Some τ₁ ->
      nnrc_type τcenv τenv e σ ->
      info_types (guard_column y sc lefts e) τ₁ σ.
    Proof.
      induction e; intros σ Hsc Hy Ht; try exact I; unfold nnrc_type in Ht; simpl in Ht.
      - simpl.
        destruct (lookup string_dec sc v) as [i| ] eqn:Hl; [ |exact I].
        inversion Ht; subst.
        eapply Hsc; eauto.
      - destruct u; try exact I.
        destruct e; try exact I.
        simpl.
        destruct (string_dec v y); [subst v|exact I].
        simpl in Ht; inversion Ht; subst.
        match goal with H: nnrc_core_type _ _ (NNRCVar _) _ |- _ => inversion H; subst end.
        match goal with H: unary_op_type (OpDot _) _ _ |- _ => inversion H; subst end.
        match goal with
        | H: lookup _ _ _ = Some (Rec ?k ?t ?pf) |- _ => exists k; exists t; exists pf
        end.
        split; [congruence|assumption].
      - destruct e2 as [ |xl'| | | | | | | | ]; try exact I.
        destruct e3 as [ |xr'| | | | | | | | ]; try exact I.
        simpl.
        destruct (string_dec v xl'); [subst xl'|exact I].
        destruct (string_dec v0 xr'); [subst xr'|exact I].
        destruct (guard_column y sc lefts e1) as [s| | ]; try exact I.
        destruct (in_dec string_dec s lefts) as [Hin| ]; [ |exact I].
        simpl in Ht; inversion Ht; subst.
        repeat match goal with
               | H: nnrc_core_type _ _ (NNRCVar _) _ |- _ => inversion H; clear H; subst
               end.
        simpl in *.
        repeat match goal with
               | H: (if ?c then Some _ else _) = Some _ |- _ =>
                 destruct c; [inversion H; clear H; subst|congruence]
               end.
        eexists; apply IHe1; eassumption.
    Qed.

    Lemma guard_left_info_types i τ₁ σ σr :
      info_types i τ₁ (Either σ σr) -> info_types (guard_left_info i) τ₁ σ.
    Proof.
      destruct i; simpl; auto.
      intros H; exists σr; exact H.
    Qed.

    Lemma type_not_free_app τcenv (l τenv:tbindings) e σ :
      (forall x, In x (map fst l) -> ~ In x (nnrc_free_vars e)) ->
      nnrc_type τcenv (l ++ τenv) e σ ->
      nnrc_type τcenv τenv e σ.
    Proof.
      induction l as [|[x τ] l IHl]; simpl; intros H Ht; trivial.
      apply IHl; auto.
      apply (@nnrc_type_remove_free_env _ τcenv nil x τ (l ++ τenv) e σ); auto.
    Qed.

    Lemma guard_outer_type τcenv (y:var) (sc:guard_scope) (l τenv:tbindings) τ₁ e σ :
      map fst l = map fst sc ->
      guard_outer y sc e = true ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) e σ ->
      nnrc_type τcenv τenv e σ.
    Proof.
      intros Hl Ho Ht.
      apply (type_not_free_app τcenv (l ++ (y,τ₁)::nil)).
      - intros x Hx; apply (guard_outer_not_in y sc); trivial.
        rewrite map_app, in_app_iff, Hl in Hx; simpl in *; tauto.
      - rewrite <- app_assoc; exact Ht.
    Qed.

    Lemma guard_key_type τcenv (y:var) (sc:guard_scope) lefts (l τenv:tbindings) τ₁ e1 e2 s k σ :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_types sc (l ++ (y,τ₁)::τenv) τ₁ ->
      guard_key y sc lefts e1 e2 = Some (s, k) ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) e1 σ ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) e2 σ ->
      exists ρ, type_field s τ₁ ρ /\ nnrc_type τcenv τenv k ρ.
    Proof.
      intros Hl Hy Hsc Hk Ht1 Ht2.
      assert (Hyd: lookup equiv_dec (l ++ (y,τ₁)::τenv) y = Some τ₁)
        by (exact (lookup_app_scope _ _ _ _ _ Hl Hy)).
      pose proof (guard_column_type τcenv y sc lefts _ τ₁ e1 σ Hsc Hyd Ht1) as Hi.
      unfold guard_key in Hk.
      destruct (guard_outer y sc e2) eqn:Ho; try discriminate.
      apply (guard_outer_type _ _ _ _ _ _ _ _ Hl Ho) in Ht2.
      destruct (guard_column y sc lefts e1); try discriminate;
        inversion Hk; subst; simpl in Hi.
      - exists σ; split; assumption.
      - destruct Hi as [σr Hi].
        exists (Either σ σr); split; trivial.
        unfold nnrc_type; simpl.
        econstructor; [apply type_OpLeft|exact Ht2].
    Qed.

    Lemma guard_cond_key_type τcenv (y:var) (sc:guard_scope) lefts (l τenv:tbindings) τ₁ c s k :
      map fst l = map fst sc ->
      ~ In y (map fst sc) ->
      scope_types sc (l ++ (y,τ₁)::τenv) τ₁ ->
      guard_cond_key y sc lefts c = Some (s, k) ->
      nnrc_type τcenv (l ++ (y,τ₁)::τenv) c Bool ->
      exists ρ, type_field s τ₁ ρ /\ nnrc_type τcenv τenv k ρ.
    Proof.
      intros Hl Hy Hsc Hk Ht.
      unfold guard_cond_key in Hk.
      destruct c as [ | | |o e1 e2| | | | | | ]; try discriminate.
      destruct o; try discriminate.
      unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
      match goal with H: binary_op_type OpEqual _ _ _ |- _ => inversion H; subst end.
      destruct (guard_key y sc lefts e1 e2) as [[s1 k1]| ] eqn:Hk1.
      - inversion Hk; subst.
        eapply guard_key_type; eauto.
      - eapply guard_key_type; eauto.
    Qed.

    (** The new body has the type of the old one, and the value looked up has
        the type of the field outside of the loop. *)
    Lemma guard_walk_type τcenv (y:var) τ₁ (τenv:tbindings) b : forall (sc:guard_scope) lefts (ext:tbindings) s k b' τ,
      map fst ext = map fst sc ->
      ~ In y (map fst sc) ->
      scope_types sc (ext ++ (y,τ₁)::τenv) τ₁ ->
      guard_walk y sc lefts b = Some (s, k, b') ->
      nnrc_type τcenv (ext ++ (y,τ₁)::τenv) b τ ->
      nnrc_type τcenv (ext ++ (y,τ₁)::τenv) b' τ
      /\ exists ρ, type_field s τ₁ ρ /\ nnrc_type τcenv τenv k ρ.
    Proof.
      induction b; intros sc lefts ext fld k b' τ Hl Hy Hsc H Ht; simpl in H; try discriminate.
      - (* let *)
        destruct (string_dec v y); try discriminate.
        destruct (guard_walk y _ lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
        inversion H; subst.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ /\ ?Q =>
          cut (nnrc_type τcenv (((v,t)::ext) ++ (y,τ₁)::τenv) b'' τ /\ Q);
            [intros [Tb Tk]; split; [unfold nnrc_type; simpl; econstructor; eauto|exact Tk]
            |eapply IHb2; try exact Hw]
        end; trivial.
        + simpl; f_equal; exact Hl.
        + simpl; intuition.
        + simpl; apply scope_types_cons; trivial.
          eapply guard_column_type; eauto.
          exact (lookup_app_scope _ _ _ _ _ Hl Hy).
      - (* if *)
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        destruct (guard_walk_if_cases y sc lefts b1 b2 b3 fld k b' H)
          as [[_ [[Hk Hb]|[b'' [Hw Hb]]]]|[_ [b'' [Hw Hb]]]]; subst b'.
        + split; trivial.
          eapply guard_cond_key_type; eauto.
        + destruct (IHb2 _ _ ext _ _ _ τ Hl Hy Hsc Hw) as [Tb Tk]; trivial.
          split; trivial.
          unfold nnrc_type; simpl; econstructor; eauto.
        + destruct (IHb3 _ _ ext _ _ _ τ Hl Hy Hsc Hw) as [Tb Tk]; trivial.
          split; trivial.
          unfold nnrc_type; simpl; econstructor; eauto.
      - (* either *)
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        destruct (guard_empty b3).
        + (* the left branch *)
          destruct (string_dec v y); try discriminate.
          destruct (guard_walk y _ _ b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          match goal with
          | H1: nnrc_core_type _ ((v,?t)::_) (nnrc_to_nnrc_base b2) _ |- _ /\ ?Q =>
            cut (nnrc_type τcenv (((v,t)::ext) ++ (y,τ₁)::τenv) b'' τ /\ Q);
              [intros [Tb Tk]; split; [unfold nnrc_type; simpl; econstructor; eauto|exact Tk]
              |eapply IHb2; try exact Hw]
          end; trivial.
          * simpl; f_equal; exact Hl.
          * simpl; intuition.
          * simpl; apply scope_types_cons; trivial.
            eapply guard_left_info_types; eapply guard_column_type; eauto.
            exact (lookup_app_scope _ _ _ _ _ Hl Hy).
        + (* the right branch *)
          destruct (guard_empty b2); try discriminate.
          destruct (string_dec v0 y); try discriminate.
          destruct (guard_walk y _ _ b3) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          match goal with
          | H1: nnrc_core_type _ ((v0,?t)::_) (nnrc_to_nnrc_base b3) _ |- _ /\ ?Q =>
            cut (nnrc_type τcenv (((v0,t)::ext) ++ (y,τ₁)::τenv) b'' τ /\ Q);
              [intros [Tb Tk]; split; [unfold nnrc_type; simpl; econstructor; eauto|exact Tk]
              |eapply IHb3; try exact Hw]
          end; trivial.
          * simpl; f_equal; exact Hl.
          * simpl; intuition.
          * simpl; apply scope_types_cons; trivial; exact I.
    Qed.

    (** On an element that the lookup finds the two bodies are equal; on
        another element the old body is empty. *)
    Lemma guard_walk_eval τcenv cenv (y:var) d (env:bindings) b : forall (sc:guard_scope) lefts (ext:bindings) τenv s k b' τ kv,
      bindings_type cenv τcenv ->
      bindings_type (ext ++ (y,d)::env) τenv ->
      nnrc_type τcenv τenv b τ ->
      map fst ext = map fst sc ->
      ~ In y (map fst sc) ->
      scope_holds sc (ext ++ (y,d)::env) d ->
      lefts_hold lefts d ->
      guard_walk y sc lefts b = Some (s, k, b') ->
      @nnrc_core_eval _ brand_relation_brands cenv env (nnrc_to_nnrc_base k) = Some kv ->
      (lookup_test s kv d = Some true ->
       @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b)
       = @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b'))
      /\ (lookup_test s kv d = Some false ->
          @nnrc_core_eval _ brand_relation_brands cenv (ext ++ (y,d)::env) (nnrc_to_nnrc_base b)
          = Some (dcoll nil)).
    Proof.
      induction b; intros sc lefts ext τenv fld k b' τ kv Hcenv Henv Ht Hl Hy Hsc Hlefts H Hkv;
        simpl in H; try discriminate.
      - (* let *)
        destruct (string_dec v y); try discriminate.
        destruct (guard_walk y _ lefts b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
        inversion H; subst.
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) ?t |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        simpl; rewrite Ew.
        match goal with
        | Hw' : data_type w ?t |- _ =>
          assert (Henv': bindings_type (((v,w)::ext) ++ (y,d)::env) ((v,t)::τenv))
            by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
        end.
        eapply (IHb2 _ _ ((v,w)::ext)); try exact Hw; try exact Hkv; try exact Hcenv;
          try exact Henv'; trivial.
        + eassumption.
        + simpl; f_equal; exact Hl.
        + simpl; intuition.
        + simpl; apply scope_holds_cons; trivial.
          eapply guard_column_holds; eauto.
          exact (lookup_app_scope _ _ _ _ _ Hl Hy).
      - (* if *)
        destruct (guard_walk_if_cases y sc lefts b1 b2 b3 fld k b' H)
          as [[He Hcases]|[He [b'' [Hw Hb]]]];
          apply guard_empty_const in He; subst.
        2: { (* the then branch is empty *)
          unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
          match goal with
          | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) Bool |- _ =>
            destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
              as [w [Ew Tw]]
          end.
          apply data_type_Bool_inv in Tw; destruct Tw as [c Hc]; subst w.
          simpl; rewrite Ew; simpl.
          destruct c; [split; reflexivity| ].
          eapply IHb3; eauto. }
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) Bool |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        destruct Hcases as [[Hk Hb]|[b'' [Hw Hb]]]; subst b'.
        + split; intros Hc;
            pose proof (guard_cond_key_eval _ cenv _ _ _ _ _ _ _ _ _ _ _ _ Hl Hy Hsc Hlefts Hk Hkv Hc Ew);
            subst w; simpl; rewrite Ew; reflexivity.
        + apply data_type_Bool_inv in Tw; destruct Tw as [c Hc]; subst w.
          simpl; rewrite Ew; simpl.
          destruct c; [ |split; reflexivity].
          eapply IHb2; eauto.
      - (* either *)
        unfold nnrc_type in Ht; simpl in Ht; inversion Ht; subst.
        match goal with
        | H1: nnrc_core_type _ _ (nnrc_to_nnrc_base b1) _ |- _ =>
          destruct (typed_nnrc_core_yields_typed_data cenv _ τenv _ Hcenv Henv H1)
            as [w [Ew Tw]]
        end.
        pose proof (guard_column_holds _ cenv y sc lefts _ d b1 w Hsc Hlefts
                      (lookup_app_scope _ _ _ _ _ Hl Hy) Ew) as Hi.
        destruct (guard_empty b3) eqn:He3.
        + (* the left branch *)
          apply guard_empty_const in He3; subst b3.
          destruct (string_dec v y); try discriminate.
          destruct (guard_walk y _ _ b2) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          simpl; rewrite Ew.
          destruct (data_type_Either_inv Tw) as [[w' [? Tw']]|[w' [? Tw']]]; subst w;
            [ |split; reflexivity].
          match goal with
          | Hw' : data_type w' ?t |- _ =>
            assert (Henv': bindings_type (((v,w')::ext) ++ (y,d)::env) ((v,t)::τenv))
              by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
          end.
          eapply (IHb2 _ _ ((v,w')::ext)); try exact Hw; try exact Hkv; try exact Hcenv;
            try exact Henv'.
          * eassumption.
          * simpl; f_equal; exact Hl.
          * simpl; intuition.
          * simpl; apply scope_holds_cons; [exact Hsc|exact (guard_left_info_holds _ _ _ Hi)].
          * exact (guard_left_fields_hold _ _ _ _ Hi Hlefts).
        + (* the right branch *)
          destruct (guard_empty b2) eqn:He2; try discriminate.
          apply guard_empty_const in He2; subst b2.
          destruct (string_dec v0 y); try discriminate.
          destruct (guard_walk y _ _ b3) as [[[s' k'] b'']| ] eqn:Hw; try discriminate.
          inversion H; subst.
          simpl; rewrite Ew.
          destruct (data_type_Either_inv Tw) as [[w' [? Tw']]|[w' [? Tw']]]; subst w;
            [split; reflexivity| ].
          match goal with
          | Hw' : data_type w' ?t |- _ =>
            assert (Henv': bindings_type (((v0,w')::ext) ++ (y,d)::env) ((v0,t)::τenv))
              by (constructor; [split; [reflexivity|exact Hw']|exact Henv])
          end.
          eapply (IHb3 _ _ ((v0,w')::ext)); try exact Hw; try exact Hkv; try exact Hcenv;
            try exact Henv'.
          * eassumption.
          * simpl; f_equal; exact Hl.
          * simpl; intuition.
          * simpl; apply scope_holds_cons; [exact Hsc|exact I].
          * exact Hlefts.
    Qed.

    (** A field that is in the type of an element is in the element. *)
    Lemma type_field_lookup_test s τ₁ ρ v d :
      type_field s τ₁ ρ ->
      data_type d τ₁ ->
      exists c, lookup_test s v d = Some c.
    Proof.
      intros [κ [τr [pf [? Hs]]]] Hd; subst.
      assert (Ht: nnrc_core_type nil (("y"%string, Rec κ τr pf)::nil)
                                 (NNRCUnop (OpDot s) (NNRCVar "y"%string)) ρ).
      { econstructor; [econstructor; exact Hs|constructor; reflexivity]. }
      destruct (typed_nnrc_core_yields_typed_data nil (("y"%string,d)::nil) _ _
                  (Forall2_nil _) (Forall2_cons ("y"%string,d) ("y"%string, Rec κ τr pf) (conj eq_refl Hd) (Forall2_nil _)) Ht) as [x [Ex _]].
      simpl in Ex.
      rewrite lookup_test_data_field.
      unfold data_field; rewrite Ex.
      eexists; reflexivity.
    Qed.

    (** When the field is compared with the content [x] of a left value [e]
        that is computed outside of the loop, [e] itself cannot be the key:
        nothing relates the types of the right values of the field and of [e],
        and a lookup needs the same type for the two. Here the field is in
        [Either Nat Unit] and [e] in [Either Nat Nat]: the loop has a type,
        the loop over the lookup has none. *)
    Example guard_key_needs_type :
      let τs := (("s"%string, Either Nat Unit)::nil) in
      let τcenv := ("b"%string, Coll (Rec Closed τs eq_refl))::("e"%string, Either Nat Nat)::nil in
      let e := NNRCGetConstant "e"%string in
      let empty := NNRCConst (dcoll nil) in
      let result := NNRCUnop OpBag (NNRCVar "y"%string) in
      let field := NNRCUnop (OpDot "s"%string) (NNRCVar "y"%string) in
      let body test :=
          NNRCEither e "x"%string (NNRCEither field "z"%string test "n"%string empty)
                     "n"%string empty in
      let loop b test := NNRCUnop OpFlatten (NNRCFor "y"%string b (body test)) in
      let test := NNRCIf (NNRCBinop OpEqual (NNRCVar "z"%string) (NNRCVar "x"%string))
                         result empty in
      let b := NNRCGetConstant "b"%string in
      nnrc_type τcenv nil (loop b test) (Coll (Rec Closed τs eq_refl))
      /\ forall τ, ~ nnrc_type τcenv nil (loop (NNRCBinop (OpBagLookup "s"%string) b e) result) τ.
    Proof.
      intros τs τcenv e empty result field body loop test b; split.
      - assert (Hempty: forall τenv, nnrc_core_type τcenv τenv empty (Coll (Rec Closed τs eq_refl)))
          by (intros; constructor; simpl; constructor; constructor).
        unfold nnrc_type; simpl.
        econstructor; [apply type_OpFlatten| ].
        econstructor; [constructor; reflexivity| ].
        econstructor; [constructor; reflexivity| |apply Hempty].
        econstructor; [ | |apply Hempty].
        + eapply type_cNNRCUnop; [ |constructor; reflexivity].
          apply type_OpDot; reflexivity.
        + econstructor; [ | |apply Hempty].
          * econstructor; [apply type_OpEqual|constructor; reflexivity|constructor; reflexivity].
          * econstructor; [apply type_OpBag|constructor; reflexivity].
      - intros τ Ht.
        unfold nnrc_type in Ht; simpl in Ht.
        inversion Ht; clear Ht; subst.
        match goal with H: nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _ => inversion H; clear H; subst end.
        match goal with H: nnrc_core_type _ _ (NNRCBinop (OpBagLookup _) _ _) _ |- _ =>
                        inversion H; clear H; subst end.
        match goal with H: binary_op_type _ _ _ _ |- _ => inversion H; clear H; subst end.
        repeat match goal with
               | H: nnrc_core_type _ _ (NNRCGetConstant _) _ |- _ => inversion H; clear H; subst
               end.
        unfold tdot, edot in *; simpl in *.
        match goal with
        | Hs: assoc_lookupr _ ?l _ = Some _, He: Some (Either _ _) = Some _,
          Hb: Some (Coll _) = Some (Coll _) |- _ =>
          apply (f_equal (option_map (@proj1_sig _ _))) in Hb; simpl in Hb;
          inversion Hb; clear Hb; inversion He; clear He; subst;
          destruct l as [|[s0 t0] [|? ?]]; try discriminate
        end.
        match goal with
        | Hs: assoc_lookupr _ _ _ = Some _, Hb: _ = map _ _ |- _ =>
          simpl in Hb; injection Hb; intros; subst;
          simpl in Hs; inversion Hs; subst
        | Hs: assoc_lookupr _ _ _ = Some _, Hb: map _ _ = _ |- _ =>
          simpl in Hb; injection Hb; intros; subst;
          simpl in Hs; inversion Hs; subst
        end.
        discriminate.
    Qed.

    (* ♯flatten({ e | y ∈ b }) ⇒ ♯flatten({ e' | y ∈ lookup_s(b, k) }) *)
    Lemma tnnrc_flatten_for_guard_lookup_arrow (y:var) (b e k e':nnrc) s :
      guard_walk y nil nil e = Some (s, k, e') ->
      tnnrc_rewrites_to
        (NNRCUnop OpFlatten (NNRCFor y b e))
        (NNRCUnop OpFlatten (NNRCFor y (NNRCBinop (OpBagLookup s) b k) e')).
    Proof.
      intros Hw τcenv τenv τout Ht.
      unfold nnrc_type in Ht; simpl in Ht.
      inversion Ht; clear Ht; subst.
      match goal with H: nnrc_core_type _ _ (NNRCFor _ _ _) _ |- _ => inversion H; clear H; subst end.
      match goal with
      | Hb: nnrc_core_type _ _ (nnrc_to_nnrc_base b) (Coll ?t),
        He: nnrc_core_type _ _ (nnrc_to_nnrc_base e) _ |- _ =>
        rename Hb into Tb; rename He into Te; rename t into τe
      end.
      destruct (guard_walk_type τcenv y τe τenv e nil nil nil s k e' _
                  eq_refl (fun x => x) ltac:(intros ? ? ? HH; discriminate HH) Hw Te)
        as [Te' [ρ [Hfield Tk]]].
      split.
      - destruct Hfield as [κ [τr [pf [? Hs]]]]; subst.
        unfold nnrc_type; simpl.
        econstructor; [eassumption| ].
        econstructor; [ |exact Te'].
        econstructor; [eapply type_OpBagLookup; exact Hs|exact Tb|exact Tk].
      - intros cenv env Hcenv Henv.
        unfold nnrc_eval.
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tb)
          as [db [Eb Db]].
        destruct (typed_nnrc_core_yields_typed_data cenv env τenv _ Hcenv Henv Tk)
          as [kv [Ek _]].
        destruct (data_type_Col_inv Db) as [l ?]; subst db.
        rewrite !flatten_for_leaf_eval.
        simpl; rewrite Eb, Ek; simpl.
        set (f' := fun z => match nnrc_core_eval brand_relation_brands cenv ((y, z) :: env)
                                                 (nnrc_to_nnrc_base e') with
                            | Some (dcoll r) => Some r
                            | _ => None
                            end).
        transitivity (lift dcoll (olift (lift_flat_map f') (bag_lookup s l kv)));
          [ |destruct (bag_lookup s l kv); reflexivity].
        rewrite <- lift_flat_map_bag_lookup.
        f_equal.
        apply lift_flat_map_ext; intros z Hz.
        assert (Tz: data_type z τe) by (exact (dcoll_coll_in_inv Hz Db)).
        destruct (type_field_lookup_test s τe ρ kv z Hfield Tz) as [c Hc].
        destruct (guard_walk_eval τcenv cenv y z env e nil nil nil ((y,τe)::τenv)
                    s k e' _ kv Hcenv
                    (Forall2_cons (y,z) (y,τe) (conj eq_refl Tz) Henv)
                    Te eq_refl (fun x => x)
                    ltac:(intros ? ? ? HH; discriminate HH)
                    ltac:(intros ? HH; destruct HH) Hw Ek) as [Htrue Hfalse].
        simpl in Htrue, Hfalse.
        rewrite Hc; simpl.
        destruct c.
        + rewrite Htrue by exact Hc; reflexivity.
        + rewrite Hfalse by exact Hc; reflexivity.
    Qed.

    Lemma tnnrc_guard_lookup_under_arrow s k t :
      tnnrc_rewrites_to (NNRCBinop (OpBagLookup s) t k) (guard_lookup_under s k t).
    Proof.
      induction t; try reflexivity.
      destruct b; try reflexivity.
      simpl; destruct (guard_closed t2 && negb (guard_closed k)); try reflexivity.
      etransitivity; [apply tnnrc_bag_lookup_swap_arrow| ].
      apply tproper_NNRCBinop; [reflexivity|exact IHt1|reflexivity].
    Qed.

    (* the same below the flatten and the loop *)
    Lemma tnnrc_flatten_for_lookup_under_arrow (y:var) s k t e :
      tnnrc_rewrites_to
        (NNRCUnop OpFlatten (NNRCFor y (NNRCBinop (OpBagLookup s) t k) e))
        (NNRCUnop OpFlatten (NNRCFor y (guard_lookup_under s k t) e)).
    Proof.
      apply tproper_NNRCUnop; [reflexivity| ].
      apply tproper_NNRCFor; [reflexivity| |reflexivity].
      apply tnnrc_guard_lookup_under_arrow.
    Qed.

    Lemma tfor_guard_lookup_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tfor_guard_lookup_fun e).
    Proof.
      destruct e as [ | | | |u e | | | | | ]; try reflexivity.
      destruct u; try reflexivity.
      destruct e as [ | | | | | |y b e | | | ]; try reflexivity.
      unfold tfor_guard_lookup_fun.
      destruct (guard_walk y nil nil e) as [[[s k] e']| ] eqn:Hw; try reflexivity.
      etransitivity; [apply tnnrc_flatten_for_guard_lookup_arrow; exact Hw| ].
      apply tnnrc_flatten_for_lookup_under_arrow.
    Qed.
  End typing.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Let empty := NNRCConst (dcoll nil).
    Let content (x:var) : nnrc := NNRCEither (NNRCVar x) "l" (NNRCVar "l") "r" (NNRCVar "r").
    Let loop (body:nnrc) : nnrc :=
      NNRCUnop OpFlatten (NNRCFor "y" (NNRCGetConstant "lineitem") body).
    Let found (key body:nnrc) : nnrc :=
      NNRCUnop OpFlatten
        (NNRCFor "y"
           (NNRCBinop (OpBagLookup "lineitem.l_orderkey") (NNRCGetConstant "lineitem") key)
           body).
    Let column : nnrc := NNRCUnop (OpDot "lineitem.l_orderkey") (NNRCVar "y").
    Let result : nnrc := NNRCUnop OpBag (NNRCVar "y").

    (* the subquery of TPC-H q04: outer is a value or NULL, as the column *)
    Example tfor_guard_lookup_q04 :
      tfor_guard_lookup_fun
        (loop
           (NNRCLet "k" column
              (NNRCEither (NNRCVar "k")
                 "v" (NNRCIf (NNRCBinop OpEqual (content "k") (content "outer")) result empty)
                 "n" empty)))
      = found (NNRCUnop OpLeft (content "outer"))
           (NNRCLet "k" column (NNRCEither (NNRCVar "k") "v" result "n" empty)).
    Proof. reflexivity. Qed.

    (* the other orientation *)
    Example tfor_guard_lookup_q04_sym :
      tfor_guard_lookup_fun
        (loop
           (NNRCLet "k" column
              (NNRCEither (NNRCVar "k")
                 "v" (NNRCIf (NNRCBinop OpEqual (content "outer") (content "k")) result empty)
                 "n" empty)))
      = found (NNRCUnop OpLeft (content "outer"))
           (NNRCLet "k" column (NNRCEither (NNRCVar "k") "v" result "n" empty)).
    Proof. reflexivity. Qed.

    (* the column is not known to be a left value: it could be NULL, with the
       content of the outer value *)
    Example tfor_guard_lookup_no_either :
      let e := loop (NNRCLet "k" column
                       (NNRCIf (NNRCBinop OpEqual (content "k") (content "outer"))
                               result empty)) in
      tfor_guard_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* the other value is computed inside of the loop *)
    Example tfor_guard_lookup_inner_value :
      let e := loop
                 (NNRCLet "k" column
                    (NNRCLet "outer" (NNRCUnop (OpDot "lineitem.l_partkey") (NNRCVar "y"))
                       (NNRCEither (NNRCVar "k")
                          "v" (NNRCIf (NNRCBinop OpEqual (content "k") (content "outer"))
                                      result empty)
                          "n" empty))) in
      tfor_guard_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* below an unrelated condition and an unrelated either *)
    Example tfor_guard_lookup_tower :
      let c := NNRCUnop (OpDot "flag") (NNRCVar "y") in
      let o := NNRCUnop (OpDot "other") (NNRCVar "y") in
      let tower e := NNRCIf c (NNRCEither o "w" e "z" empty) empty in
      tfor_guard_lookup_fun
        (loop
           (tower
              (NNRCEither column
                 "v" (NNRCIf (NNRCBinop OpEqual
                                (NNRCEither column "l" (NNRCVar "l") "r" (NNRCVar "r"))
                                (content "outer")) result empty)
                 "n" empty)))
      = found (NNRCUnop OpLeft (content "outer"))
              (tower (NNRCEither column "v" result "n" empty)).
    Proof. reflexivity. Qed.

    (* below a test whose then-branch is empty *)
    Example tfor_guard_lookup_empty_then :
      let test e :=
          NNRCLet "z" (NNRCGetConstant "orders")
            (NNRCIf (NNRCBinop OpLe (NNRCUnop OpCount (NNRCVar "z")) (NNRCConst (dnat 0%Z)))
                    empty e) in
      tfor_guard_lookup_fun
        (loop (test (NNRCIf (NNRCBinop OpEqual column (NNRCVar "outer")) result empty)))
      = found (NNRCVar "outer") (test result).
    Proof. reflexivity. Qed.

    (* the equality that such a test is on holds only in the empty branch: it
       is not a key, and there is no other one below *)
    Example tfor_guard_lookup_empty_then_no_key :
      let e := loop (NNRCIf (NNRCBinop OpEqual column (NNRCVar "outer")) empty result) in
      tfor_guard_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* a plain equality, below a let *)
    Example tfor_guard_lookup_plain :
      tfor_guard_lookup_fun
        (loop (NNRCLet "k" column
                 (NNRCIf (NNRCBinop OpEqual (NNRCVar "k") (NNRCVar "outer")) result empty)))
      = found (NNRCVar "outer") (NNRCLet "k" column result).
    Proof. reflexivity. Qed.

    (* the loops of TPC-H q03, with the names of the plan: the variables are
       shadowed. The column is read through the left binder of its either. *)
    Let column_of (x:var) (s:string) : nnrc := NNRCUnop (OpDot s) (NNRCVar x).
    Let left_of (e:nnrc) (x:var) (e1:nnrc) : nnrc := NNRCEither e x e1 "teitherR$1" empty.
    Let equal_vars (x z:var) : nnrc := NNRCBinop OpEqual (NNRCVar x) (NNRCVar z).
    Let date : nnrc := NNRCConst (dnat 19950315%Z).

    (* the value looked up is a left binder bound outside of the loop, whose
       name is bound again below the test *)
    Let lineitem (bag:nnrc) (test:nnrc -> nnrc) : nnrc :=
      NNRCUnop OpFlatten
        (NNRCFor "tmap$0" bag
           (left_of (column_of "tmap$0" "lineitem.l_orderkey") "teitherL$2"
              (test
                 (left_of (column_of "tmap$0" "lineitem.l_shipdate") "teitherL$1"
                    (NNRCIf (NNRCBinop OpLt date (NNRCVar "teitherL$1"))
                            (NNRCUnop OpBag (NNRCVar "tmap$0")) empty))))).

    Example tfor_guard_lookup_q03_lineitem :
      tfor_guard_lookup_fun
        (lineitem (NNRCGetConstant "lineitem")
           (fun e => NNRCIf (equal_vars "teitherL$2" "teitherL$1") e empty))
      = lineitem
          (NNRCBinop (OpBagLookup "lineitem.l_orderkey") (NNRCGetConstant "lineitem")
             (NNRCUnop OpLeft (NNRCVar "teitherL$1")))
          (fun e => e).
    Proof. reflexivity. Qed.

    (* the same, when the name is bound again above the test *)
    Example tfor_guard_lookup_rebound :
      let e := lineitem (NNRCGetConstant "lineitem")
                 (fun e =>
                    left_of (column_of "tmap$0" "lineitem.l_partkey") "teitherL$1"
                      (NNRCIf (equal_vars "teitherL$2" "teitherL$1") e empty)) in
      tfor_guard_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* the value compared is the content of a left value that is computed
       outside of the loop, but whose either is in the loop: the loop is not
       changed, see [guard_key_needs_type] *)
    Example tfor_guard_lookup_q03_orders :
      let e :=
          NNRCUnop OpFlatten
            (NNRCFor "tmap$1" (NNRCGetConstant "orders")
               (left_of (column_of "tmap$1" "orders.o_orderdate") "teitherL$2"
                  (NNRCIf (NNRCBinop OpLt (NNRCVar "teitherL$2") date)
                     (left_of (column_of "tmap$2" "customer.c_mktsegment") "teitherL$2"
                        (NNRCIf (NNRCBinop OpEqual (NNRCVar "teitherL$2")
                                           (NNRCConst (dstring "BUILDING")))
                           (left_of (column_of "tmap$2" "customer.c_custkey") "teitherL$2"
                              (left_of (column_of "tmap$1" "orders.o_custkey") "teitherL$1"
                                 (NNRCIf (equal_vars "teitherL$2" "teitherL$1")
                                         (NNRCUnop OpBag (NNRCVar "tmap$1")) empty)))
                           empty))
                     empty))) in
      tfor_guard_lookup_fun e = e.
    Proof. reflexivity. Qed.

    (* below an either whose left branch is empty *)
    Example tfor_guard_lookup_right :
      let guarded e := NNRCEither (NNRCUnop (OpDot "other") (NNRCVar "y")) "n" empty "w" e in
      tfor_guard_lookup_fun
        (loop (guarded (NNRCEither column
                          "v" (NNRCIf (NNRCBinop OpEqual (NNRCVar "outer") (NNRCVar "v"))
                                      result empty)
                          "n" empty)))
      = found (NNRCUnop OpLeft (NNRCVar "outer"))
              (guarded (NNRCEither column "v" result "n" empty)).
    Proof. reflexivity. Qed.

    (* a loop that compares a column to a constant and another one to a value
       that changes when the loop is run again, as in TPC-H q10 *)
    Let flag_is (c:string) (e:nnrc) : nnrc :=
      left_of (column_of "y" "lineitem.l_returnflag") "f"
        (NNRCIf (NNRCBinop OpEqual (NNRCVar "f") (NNRCConst (dstring c))) e empty).
    Let flag (e:nnrc) : nnrc := left_of (column_of "y" "lineitem.l_returnflag") "f" e.
    Let order_is (e:nnrc) : nnrc :=
      left_of (column_of "y" "lineitem.l_orderkey") "o" (NNRCIf (equal_vars "o" "key") e empty).
    Let order (e:nnrc) : nnrc := left_of (column_of "y" "lineitem.l_orderkey") "o" e.

    (* the constant is tested first: the join key is looked up, and the test of
       the constant stays *)
    Example tfor_guard_lookup_constant_above :
      tfor_guard_lookup_fun (loop (flag_is "R" (order_is result)))
      = found (NNRCUnop OpLeft (NNRCVar "key")) (flag_is "R" (order result)).
    Proof. reflexivity. Qed.

    (* the second time, the constant is looked up in the result *)
    Example tfor_guard_lookup_constant_above_twice :
      tfor_guard_lookup_fun (tfor_guard_lookup_fun (loop (flag_is "R" (order_is result))))
      = NNRCUnop OpFlatten
          (NNRCFor "y"
             (NNRCBinop (OpBagLookup "lineitem.l_returnflag")
                (NNRCBinop (OpBagLookup "lineitem.l_orderkey") (NNRCGetConstant "lineitem")
                           (NNRCUnop OpLeft (NNRCVar "key")))
                (NNRCUnop OpLeft (NNRCConst (dstring "R"))))
             (flag (order result))).
    Proof. reflexivity. Qed.

    (* the join key is tested first *)
    Example tfor_guard_lookup_constant_below :
      tfor_guard_lookup_fun (loop (order_is (flag_is "R" result)))
      = found (NNRCUnop OpLeft (NNRCVar "key")) (order (flag_is "R" result)).
    Proof. reflexivity. Qed.

    (* two constants: the first one *)
    Example tfor_guard_lookup_two_constants :
      let status e :=
          left_of (column_of "y" "lineitem.l_linestatus") "f"
            (NNRCIf (NNRCBinop OpEqual (NNRCVar "f") (NNRCConst (dstring "F"))) e empty) in
      tfor_guard_lookup_fun (loop (flag_is "R" (status result)))
      = NNRCUnop OpFlatten
          (NNRCFor "y"
             (NNRCBinop (OpBagLookup "lineitem.l_returnflag") (NNRCGetConstant "lineitem")
                        (NNRCUnop OpLeft (NNRCConst (dstring "R"))))
             (flag (status result))).
    Proof. reflexivity. Qed.

    Let over (bag body:nnrc) : nnrc := NNRCUnop OpFlatten (NNRCFor "y" bag body).
    Let lookup (s:string) (bag key:nnrc) : nnrc :=
      NNRCBinop (OpBagLookup s) bag (NNRCUnop OpLeft key).
    Let table : nnrc := NNRCGetConstant "lineitem".
    Let constant (c:string) : nnrc := NNRCConst (dstring c).

    (* the loop is already over the lookup of a constant: the join key is
       looked up below it *)
    Example tfor_guard_lookup_under_constant :
      tfor_guard_lookup_fun
        (over (lookup "lineitem.l_returnflag" table (constant "R")) (order_is result))
      = over (lookup "lineitem.l_returnflag"
                     (lookup "lineitem.l_orderkey" table (NNRCVar "key")) (constant "R"))
             (order result).
    Proof. reflexivity. Qed.

    (* two constants, as in TPC-H q17: below both *)
    Example tfor_guard_lookup_under_two_constants :
      tfor_guard_lookup_fun
        (over (lookup "lineitem.l_linestatus"
                      (lookup "lineitem.l_returnflag" table (constant "R")) (constant "F"))
              (order_is result))
      = over (lookup "lineitem.l_linestatus"
                     (lookup "lineitem.l_returnflag"
                             (lookup "lineitem.l_orderkey" table (NNRCVar "key"))
                             (constant "R")) (constant "F"))
             (order result).
    Proof. reflexivity. Qed.

    (* the lookup of another join key: above it *)
    Example tfor_guard_lookup_over_key :
      tfor_guard_lookup_fun
        (over (lookup "lineitem.l_partkey" table (NNRCVar "part")) (order_is result))
      = over (lookup "lineitem.l_orderkey"
                     (lookup "lineitem.l_partkey" table (NNRCVar "part")) (NNRCVar "key"))
             (order result).
    Proof. reflexivity. Qed.

    (* the second lookup is also the one of a constant: above the first one *)
    Example tfor_guard_lookup_constant_over_constant :
      tfor_guard_lookup_fun
        (over (lookup "lineitem.l_linestatus" table (constant "F")) (flag_is "R" result))
      = over (lookup "lineitem.l_returnflag"
                     (lookup "lineitem.l_linestatus" table (constant "F")) (constant "R"))
             (flag result).
    Proof. reflexivity. Qed.
  End examples.

End NNRCGuardLookup.
