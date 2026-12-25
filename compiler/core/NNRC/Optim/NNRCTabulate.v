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

(** An inner loop whose body computes, with a loop, a value that depends on
    the element only:

    { ... f(y) ... | y in v }

    The values of [f] are computed first, in a table that has one record for
    each element, and the loop is over the table:

    { let y := p.key in ... p.val ... | p in { [val: f(y)] ++ [key: y] | y in v } }

    When this loop is inside of another one, the table does not depend on the
    enclosing loop: it can be computed once, before it. *)

Require Import String.
Require Import List.
Require Import Bool.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import cNNRCShadow.
Require Import TNNRCEq.
Require Import NNRCRewriteUtil.

Section NNRCTabulate.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    (** [e] contains a loop; a group by is one. *)
    Fixpoint nnrc_tabulate_has_loop (e:nnrc) : bool :=
      match e with
      | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ => false
      | NNRCBinop _ e1 e2 => nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2
      | NNRCUnop _ e1 => nnrc_tabulate_has_loop e1
      | NNRCLet _ e1 e2 => nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2
      | NNRCFor _ _ _ => true
      | NNRCIf e1 e2 e3 =>
        nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2 || nnrc_tabulate_has_loop e3
      | NNRCEither e1 _ e2 _ e3 =>
        nnrc_tabulate_has_loop e1 || nnrc_tabulate_has_loop e2 || nnrc_tabulate_has_loop e3
      | NNRCGroupBy _ _ _ => true
      end.

    (** The record of the table for the element [y]. The fields are in this
        order so that the keys of the JavaScript object are sorted. *)
    Definition nnrc_tabulate_pair (y:var) (f:nnrc) : nnrc :=
      NNRCBinop OpRecConcat (NNRCUnop (OpRec "val") f) (NNRCUnop (OpRec "key") (NNRCVar y)).

    (** The construction of a record: it is never taken whole, its costly part
        is taken instead. *)
    Definition nnrc_tabulate_is_rec (e:nnrc) : bool :=
      match e with
      | NNRCUnop (OpRec _) _ | NNRCBinop OpRecConcat _ _ => true
      | _ => false
      end.

    Definition nnrc_tabulate_mem (x:var) (l:list var) : bool :=
      if in_dec string_dec x l then true else false.

    (** [e] can be computed from the element [y] alone: it contains a loop,
        uses [y], uses only [y] and variables of [allowed], and uses no
        variable of [avoid], the binders crossed on the way to it. *)
    Definition nnrc_tabulate_takeable (y:var) (allowed avoid:list var) (e:nnrc) : bool :=
      nnrc_tabulate_has_loop e
      && nnrc_tabulate_mem y (nnrc_free_vars e)
      && forallb (fun x => nnrc_tabulate_mem x (y::allowed) && negb (nnrc_tabulate_mem x avoid))
                 (nnrc_free_vars e).

    (** [nnrc_tabulate_split y allowed avoid r e = Some (f, e')]: [f] is the
        first takeable sub-expression of [e], except for the constructions of
        records, in a position that is always evaluated, and [e'] is [e] with
        [r] at that place. *)
    Fixpoint nnrc_tabulate_split (y:var) (allowed avoid:list var) (r:nnrc) (e:nnrc)
      : option (nnrc*nnrc) :=
      if nnrc_tabulate_takeable y allowed avoid e && negb (nnrc_tabulate_is_rec e)
      then Some (e, r)
      else
        match e with
        | NNRCUnop u e1 =>
          match nnrc_tabulate_split y allowed avoid r e1 with
          | Some (f, e1') => Some (f, NNRCUnop u e1')
          | None => None
          end
        | NNRCBinop b e1 e2 =>
          match nnrc_tabulate_split y allowed avoid r e1 with
          | Some (f, e1') => Some (f, NNRCBinop b e1' e2)
          | None =>
            match nnrc_tabulate_split y allowed avoid r e2 with
            | Some (f, e2') => Some (f, NNRCBinop b e1 e2')
            | None => None
            end
          end
        | NNRCLet x e1 e2 =>
          match nnrc_tabulate_split y allowed avoid r e1 with
          | Some (f, e1') => Some (f, NNRCLet x e1' e2)
          | None =>
            match nnrc_tabulate_split y allowed (x::avoid) r e2 with
            | Some (f, e2') => Some (f, NNRCLet x e1 e2')
            | None => None
            end
          end
        | _ => None
        end.

    (** The rewrite of an inner loop over a variable of [allowed]. When the
        whole body is takeable the whole loop is already independent of the
        enclosing one, and there is nothing to do; this is the case of the
        table that this rewrite makes. *)
    Definition tfor_tabulate_inner (allowed:list var) (e:nnrc) : nnrc :=
      match e with
      | NNRCFor y (NNRCVar v) body =>
        if nnrc_tabulate_mem v allowed && negb (nnrc_tabulate_takeable y allowed nil body)
        then
          let p := really_fresh_in nnrc_unshadow_sep "ttab$" nil e in
          match nnrc_tabulate_split y allowed nil (NNRCUnop (OpDot "val") (NNRCVar p)) body with
          | Some (f, body') =>
            NNRCFor p (NNRCFor y (NNRCVar v) (nnrc_tabulate_pair y f))
                    (NNRCLet y (NNRCUnop (OpDot "key") (NNRCVar p)) body')
          | None => e
          end
        else e
      | _ => e
      end.
  End rewrite.

  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    (* sum { u.a | u in y.0 } *)
    Let total (y:var) : nnrc :=
      NNRCUnop OpNatSum (NNRCFor "u" (NNRCUnop (OpDot "0") (NNRCVar y))
                                 (NNRCUnop (OpDot "a") (NNRCVar "u"))).
    Let lt (e1 e2:nnrc) : nnrc := NNRCUnop OpLeft (NNRCBinop OpLt e1 e2).
    (* the rest of the body depends on the variable [s] of the enclosing loop *)
    Let rest (a:var) : nnrc := NNRCBinop OpEqual (NNRCVar "s") (NNRCVar a).
    Let loop (body:nnrc) : nnrc := NNRCFor "g" (NNRCVar "t") body.
    Let val : nnrc := NNRCUnop (OpDot "val") (NNRCVar "ttab$").
    Let tabulated (f body:nnrc) : nnrc :=
      NNRCFor "ttab$" (NNRCFor "g" (NNRCVar "t") (nnrc_tabulate_pair "g" f))
              (NNRCLet "g" (NNRCUnop (OpDot "key") (NNRCVar "ttab$")) body).
    Let allowed : list var := "t"::"w"::nil.

    (* the value of a let *)
    Example tfor_tabulate_inner_let :
      tfor_tabulate_inner allowed (loop (NNRCLet "a" (NNRCUnop OpLeft (total "g")) (rest "a")))
      = tabulated (NNRCUnop OpLeft (total "g")) (NNRCLet "a" val (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* a let in the value of a let: here [s] keeps the inner let from being taken whole *)
    Example tfor_tabulate_inner_nested_let :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (NNRCLet "b" (total "g") (rest "b")) (rest "a")))
      = tabulated (total "g") (NNRCLet "a" (NNRCLet "b" val (rest "b")) (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* the operand of an operator: [s] is not allowed *)
    Example tfor_tabulate_inner_operand :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (lt (total "g") (NNRCVar "s")) (rest "a")))
      = tabulated (total "g") (NNRCLet "a" (lt val (NNRCVar "s")) (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* the same with an allowed variable: the comparison is taken too *)
    Example tfor_tabulate_inner_operand_allowed :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (lt (total "g") (NNRCVar "w")) (rest "a")))
      = tabulated (lt (total "g") (NNRCVar "w")) (NNRCLet "a" val (rest "a")).
    Proof. vm_compute; reflexivity. Qed.

    (* the body of a let *)
    Example tfor_tabulate_inner_let_body :
      tfor_tabulate_inner allowed
        (loop (NNRCLet "a" (NNRCVar "s") (NNRCBinop OpEqual (NNRCVar "a") (total "g"))))
      = tabulated (total "g") (NNRCLet "a" (NNRCVar "s") (NNRCBinop OpEqual (NNRCVar "a") val)).
    Proof. vm_compute; reflexivity. Qed.

    (* the sub-expression uses the variable of a let above it, that hides an
       allowed one *)
    Example tfor_tabulate_inner_crossed_binder :
      let e := loop (NNRCLet "w" (NNRCVar "s")
                             (NNRCFor "u" (NNRCUnop (OpDot "0") (NNRCVar "g")) (NNRCVar "w"))) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the sub-expression, a loop, uses a variable that is not allowed *)
    Example tfor_tabulate_inner_not_allowed :
      let e := loop (NNRCLet "a" (NNRCFor "u" (NNRCUnop (OpDot "0") (NNRCVar "g")) (NNRCVar "s"))
                             (rest "a")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the sub-expression does not use the element *)
    Example tfor_tabulate_inner_no_element :
      let e := loop (NNRCLet "a" (total "w") (rest "a")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the whole body is takeable *)
    Example tfor_tabulate_inner_whole_body :
      let e := loop (NNRCLet "a" (total "g") (lt (NNRCVar "a") (NNRCVar "w"))) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* no takeable expression under an if: it is not always evaluated *)
    Example tfor_tabulate_inner_if :
      let e := loop (NNRCIf (rest "g") (total "g") (NNRCVar "s")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* a record is not taken whole, the value of its field is *)
    Example nnrc_tabulate_split_pair :
      nnrc_tabulate_split "g" allowed nil val (nnrc_tabulate_pair "g" (total "g"))
      = Some (total "g", nnrc_tabulate_pair "g" val).
    Proof. vm_compute; reflexivity. Qed.

    (* the loop that makes a table is not rewritten again *)
    Example tfor_tabulate_inner_table :
      let e := loop (nnrc_tabulate_pair "g" (total "g")) in
      tfor_tabulate_inner allowed e = e.
    Proof. vm_compute; reflexivity. Qed.
  End examples.

  (** ** Properties of the split *)
  Section split.
    Context {fruntime:foreign_runtime}.

    Lemma nnrc_tabulate_mem_true x l : nnrc_tabulate_mem x l = true <-> In x l.
    Proof.
      unfold nnrc_tabulate_mem; destruct (in_dec string_dec x l); split; intros; trivial;
        [discriminate | contradiction].
    Qed.

    Lemma nnrc_tabulate_takeable_avoid y allowed avoid e x :
      nnrc_tabulate_takeable y allowed avoid e = true ->
      In x avoid -> ~ In x (nnrc_free_vars e).
    Proof.
      unfold nnrc_tabulate_takeable; intros H inx infx.
      apply andb_prop in H; destruct H as [_ H].
      rewrite forallb_forall in H; specialize (H x infx).
      apply andb_prop in H; destruct H as [_ H].
      rewrite (proj2 (nnrc_tabulate_mem_true x avoid) inx) in H; discriminate.
    Qed.

    (** Bindings of variables that are not free do not matter. *)
    Lemma nnrc_eval_remove_free_prefix {h cenv} l env e :
      (forall x, In x (domain l) -> ~ In x (nnrc_free_vars e)) ->
      @nnrc_eval _ h cenv (l ++ env) e = @nnrc_eval _ h cenv env e.
    Proof.
      induction l as [ | [x d] l IH]; intros H; trivial.
      transitivity (@nnrc_eval _ h cenv (l ++ env) e).
      - apply (nnrc_eval_remove_free_env nil x d (l ++ env) e).
        apply H; left; reflexivity.
      - apply IH; intros z inz; apply H; right; exact inz.
    Qed.
  End split.

  (* Splits a hypothesis [nnrc_tabulate_split _ _ _ _ _ = Some _] into the
     cases of the definition. *)
  Local Ltac split_cases H :=
    cbn [nnrc_tabulate_split] in H;
    repeat match type of H with
           | context [if ?c then _ else _] =>
             let E := fresh "take" in destruct c eqn:E
           | context [match nnrc_tabulate_split ?y ?a ?b ?r ?e with _ => _ end] =>
             let E := fresh "ext" in destruct (nnrc_tabulate_split y a b r e) as [[? ?] | ] eqn:E
           end;
    try discriminate; inversion H; subst; clear H.

  Section split_eval.
    Context {fruntime:foreign_runtime}.

    (** [l] holds the variables of the lets above the current position. If
        [r] has there the value of the expression taken out, the rest has the
        value of the original expression. *)
    Lemma nnrc_tabulate_split_eval h cenv y allowed p r pr d vf env e :
      forall avoid f e',
        nnrc_tabulate_split y allowed avoid r e = Some (f, e') ->
        ~ In p (nnrc_free_vars e) ->
        ~ In p (nnrc_bound_vars e) ->
        @nnrc_eval _ h cenv ((y,d)::env) f = Some vf ->
        (forall l0, ~ In p (domain l0) ->
                   @nnrc_eval _ h cenv (l0 ++ (y,d)::(p,pr)::env) r = Some vf) ->
        forall l,
          ~ In p (domain l) ->
          (forall x, In x (domain l) -> In x avoid) ->
          @nnrc_eval _ h cenv (l ++ (y,d)::(p,pr)::env) e'
          = @nnrc_eval _ h cenv (l ++ (y,d)::env) e.
    Proof.
      assert (drop: forall a l, ~ In p (nnrc_free_vars a) ->
                 @nnrc_eval _ h cenv (l ++ (y,d)::(p,pr)::env) a
                 = @nnrc_eval _ h cenv (l ++ (y,d)::env) a).
      { intros a l nin.
        pose proof (@nnrc_eval_remove_free_env _ h cenv (l ++ (y,d)::nil) p pr env a nin) as D.
        rewrite <- ! app_assoc in D; exact D. }
      induction e; intros avoid f' e' H nfree nbound evf evr pre npl sub; split_cases H;
        try (apply andb_prop in take; destruct take as [take _];
             rewrite evr by exact npl;
             rewrite nnrc_eval_remove_free_prefix;
             [ symmetry; exact evf
             | intros x inx; exact (nnrc_tabulate_takeable_avoid _ _ _ _ _ take (sub x inx)) ]);
        simpl in nfree, nbound;
        repeat rewrite in_app_iff in nfree;
        repeat (rewrite in_app_iff in nbound || simpl in nbound).
      - (* binop, first operand *)
        pose proof (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) evf evr pre npl sub) as IH.
        pose proof (drop e2 pre ltac:(tauto)) as D.
        unfold nnrc_eval in *; simpl; rewrite IH, D; reflexivity.
      - (* binop, second operand *)
        pose proof (IHe2 _ _ _ ext0 ltac:(tauto) ltac:(tauto) evf evr pre npl sub) as IH.
        pose proof (drop e1 pre ltac:(tauto)) as D.
        unfold nnrc_eval in *; simpl; rewrite IH, D; reflexivity.
      - (* unop *)
        pose proof (IHe _ _ _ ext nfree nbound evf evr pre npl sub) as IH.
        unfold nnrc_eval in *; simpl; rewrite IH; reflexivity.
      - (* let, bound expression *)
        assert (nine2: ~ In p (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; [intro; subst; tauto | trivial]).
        pose proof (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) evf evr pre npl sub) as IH.
        pose proof (fun dx => drop e2 ((v,dx)::pre) nine2) as D.
        unfold nnrc_eval in *; simpl in *; rewrite IH.
        destruct (nnrc_core_eval h cenv (pre ++ (y,d)::env) (nnrc_to_nnrc_base e1)); trivial.
      - (* let, body *)
        assert (nine2: ~ In p (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; [intro; subst; tauto | trivial]).
        pose proof (fun dx => IHe2 _ _ _ ext0 nine2 ltac:(tauto) evf evr ((v,dx)::pre)
                                   ltac:(simpl; tauto)
                                   ltac:(simpl; intros z [?|?]; [left; trivial | right; auto])) as IH.
        pose proof (drop e1 pre ltac:(tauto)) as D.
        unfold nnrc_eval in *; simpl in *; rewrite D.
        destruct (nnrc_core_eval h cenv (pre ++ (y,d)::env) (nnrc_to_nnrc_base e1)); trivial.
    Qed.
  End split_eval.

  (** ** Typing *)
  Section typing.
    Context {m:basic_model}.
    Local Open Scope string_scope.
    Local Open Scope list_scope.

    Lemma nnrc_type_remove_free_prefix {τcenv} l Γ e τ :
      (forall x, In x (domain l) -> ~ In x (nnrc_free_vars e)) ->
      nnrc_type τcenv (l ++ Γ) e τ -> nnrc_type τcenv Γ e τ.
    Proof.
      induction l as [ | [x d] l IH]; intros H typ; trivial.
      apply IH.
      - intros z inz; apply H; right; exact inz.
      - apply (proj1 (nnrc_type_remove_free_env nil x d (l ++ Γ) e τ
                        (H x (or_introl eq_refl)))); exact typ.
    Qed.

    Local Ltac grab e T :=
      match goal with H : nnrc_core_type _ _ (nnrc_to_nnrc_base e) _ |- _ => rename H into T end.

    (** The expression taken out has a type [σ] when only the element is
        bound, and the rest keeps its type if [r] has type [σ]. *)
    Lemma nnrc_tabulate_split_type τcenv y allowed p r τy Γ e :
      forall avoid f e',
        nnrc_tabulate_split y allowed avoid r e = Some (f, e') ->
        ~ In p (nnrc_free_vars e) ->
        ~ In p (nnrc_bound_vars e) ->
        forall l τ,
          ~ In p (domain l) ->
          (forall x, In x (domain l) -> In x avoid) ->
          nnrc_type τcenv (l ++ (y,τy)::Γ) e τ ->
          exists σ,
            nnrc_type τcenv ((y,τy)::Γ) f σ
            /\ forall τp,
                (forall l', ~ In p (domain l') ->
                            nnrc_type τcenv (l' ++ (y,τy)::(p,τp)::Γ) r σ) ->
                nnrc_type τcenv (l ++ (y,τy)::(p,τp)::Γ) e' τ.
    Proof.
      assert (drop: forall a l τp τ, ~ In p (nnrc_free_vars a) ->
                 nnrc_type τcenv (l ++ (y,τy)::Γ) a τ ->
                 nnrc_type τcenv (l ++ (y,τy)::(p,τp)::Γ) a τ).
      { intros a l τp τ nin typ.
        pose proof (@nnrc_type_remove_free_env _ τcenv (l ++ (y,τy)::nil) p τp Γ a τ nin) as D.
        rewrite <- ! app_assoc in D; exact (proj2 D typ). }
      induction e; intros avoid f' e' H nfree nbound pre τ npl sub typ; split_cases H;
        try (apply andb_prop in take; destruct take as [take _];
             exists τ; split;
             [ apply (nnrc_type_remove_free_prefix pre); [ | exact typ];
               intros x inx; exact (nnrc_tabulate_takeable_avoid _ _ _ _ _ take (sub x inx))
             | intros τp typr; apply typr; exact npl ]);
        simpl in nfree, nbound;
        repeat rewrite in_app_iff in nfree;
        repeat (rewrite in_app_iff in nbound || simpl in nbound);
        unfold nnrc_type in typ; simpl in typ; inversion typ; subst.
      - (* binop, first operand *)
        grab e1 T1.
        grab e2 T2.
        destruct (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) pre _ npl sub T1) as [σ [tf te]].
        exists σ; split; trivial; intros τp typr.
        specialize (te τp typr).
        pose proof (drop e2 pre τp _ ltac:(tauto) T2) as D.
        unfold nnrc_type in *; simpl; econstructor; eauto.
      - (* binop, second operand *)
        grab e1 T1.
        grab e2 T2.
        destruct (IHe2 _ _ _ ext0 ltac:(tauto) ltac:(tauto) pre _ npl sub T2) as [σ [tf te]].
        exists σ; split; trivial; intros τp typr.
        specialize (te τp typr).
        pose proof (drop e1 pre τp _ ltac:(tauto) T1) as D.
        unfold nnrc_type in *; simpl; econstructor; eauto.
      - (* unop *)
        grab e T.
        destruct (IHe _ _ _ ext nfree nbound pre _ npl sub T) as [σ [tf te]].
        exists σ; split; trivial; intros τp typr.
        specialize (te τp typr).
        unfold nnrc_type in *; simpl; econstructor; eauto.
      - (* let, bound expression *)
        assert (nine2: ~ In p (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; [intro; subst; tauto | trivial]).
        grab e1 T1.
        grab e2 T2.
        destruct (IHe1 _ _ _ ext ltac:(tauto) ltac:(tauto) pre _ npl sub T1) as [σ [tf te]].
        exists σ; split; trivial; intros τp typr.
        specialize (te τp typr).
        pose proof (drop e2 ((v,τ₁)::pre) τp _ nine2 T2) as D.
        unfold nnrc_type in *; simpl in *; econstructor; eauto.
      - (* let, body *)
        assert (nine2: ~ In p (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; [intro; subst; tauto | trivial]).
        grab e1 T1.
        grab e2 T2.
        destruct (IHe2 _ _ _ ext0 nine2 ltac:(tauto) ((v,τ₁)::pre) _
                       ltac:(simpl; tauto)
                       ltac:(simpl; intros z [?|?]; [left; trivial | right; auto]) T2)
          as [σ [tf te]].
        exists σ; split; trivial; intros τp typr.
        specialize (te τp typr).
        pose proof (drop e1 pre τp _ ltac:(tauto) T1) as D.
        unfold nnrc_type in *; simpl in *; econstructor; eauto.
    Qed.

    Lemma nnrc_tabulate_pair_sorted (τy σ:rtype) :
      is_list_sorted ODT_lt_dec (domain (("key",τy)::("val",σ)::nil)) = true.
    Proof. reflexivity. Qed.

    (** The type of a record of the table. *)
    Definition nnrc_tabulate_pair_type (τy σ:rtype) : rtype :=
      Rec Closed (("key",τy)::("val",σ)::nil) (nnrc_tabulate_pair_sorted τy σ).

    Lemma nnrc_tabulate_pair_typed {τcenv} Γ y f τy σ :
      nnrc_type τcenv ((y,τy)::Γ) f σ ->
      nnrc_type τcenv ((y,τy)::Γ) (nnrc_tabulate_pair y f) (nnrc_tabulate_pair_type τy σ).
    Proof.
      intros typ.
      unfold nnrc_type, nnrc_tabulate_pair, nnrc_tabulate_pair_type in *; simpl.
      eapply type_cNNRCBinop with (τ₁ := Rec Closed (("val",σ)::nil) eq_refl)
                                  (τ₂ := Rec Closed (("key",τy)::nil) eq_refl).
      - apply type_OpRecConcat; reflexivity.
      - econstructor; [apply type_OpRec | exact typ].
      - econstructor; [apply type_OpRec | ].
        constructor; simpl; dest_eqdec; congruence.
    Qed.

    (** The loop over the table, for any collection. *)
    Lemma tfor_tabulate_arrow y e1 body allowed p f body' :
      ~ In p (nnrc_free_vars (NNRCFor y e1 body)) ->
      ~ In p (nnrc_bound_vars (NNRCFor y e1 body)) ->
      nnrc_tabulate_split y allowed nil (NNRCUnop (OpDot "val") (NNRCVar p)) body
      = Some (f, body') ->
      tnnrc_rewrites_to
        (NNRCFor y e1 body)
        (NNRCFor p (NNRCFor y e1 (nnrc_tabulate_pair y f))
                 (NNRCLet y (NNRCUnop (OpDot "key") (NNRCVar p)) body')).
    Proof.
      intros nfree nbound ext τcenv τenv τout typ.
      simpl in nfree, nbound.
      rewrite in_app_iff in nfree, nbound.
      assert (neq: p <> y) by (intro; subst; tauto).
      assert (nfb: ~ In p (nnrc_free_vars body))
        by (intro; apply nfree; right; apply remove_in_neq; congruence).
      assert (nbb: ~ In p (nnrc_bound_vars body)) by tauto.
      unfold nnrc_type in typ; simpl in typ; inversion typ; subst.
      rename H4 into T1, H5 into T2.
      destruct (nnrc_tabulate_split_type τcenv y allowed p _ τ₁ τenv body
                  _ _ _ ext nfb nbb nil _ (fun x => x) (fun x inx => inx) T2) as [σ [tf tb]].
      simpl in tb.
      assert (lookp: forall A (l:list (var*A)) a b env,
                 ~ In p (domain l) ->
                 lookup equiv_dec (l ++ (y,a)::(p,b)::env) p = Some b).
      { induction l as [ | [z c] l IH]; simpl; intros a b env nin.
        - destruct (equiv_dec p y); [congruence | ].
          destruct (equiv_dec p p); congruence.
        - destruct (equiv_dec p z); [ | apply IH; tauto].
          elim nin; left; symmetry; assumption. }
      split.
      - specialize (tb (nnrc_tabulate_pair_type τ₁ σ)).
        unfold nnrc_type in *; simpl.
        econstructor.
        + econstructor; [exact T1 | ].
          exact (nnrc_tabulate_pair_typed τenv y f τ₁ σ tf).
        + econstructor.
          * eapply type_cNNRCUnop with (τ₁ := nnrc_tabulate_pair_type τ₁ σ);
              [eapply type_OpDot; reflexivity | ].
            apply type_cNNRCVar; simpl; dest_eqdec; congruence.
          * apply tb; intros l' nin; simpl.
            eapply type_cNNRCUnop with (τ₁ := nnrc_tabulate_pair_type τ₁ σ);
              [eapply type_OpDot; reflexivity | ].
            apply type_cNNRCVar; apply lookp; exact nin.
      - intros cenv env tcenv tenv.
        assert (elements: forall l,
                   nnrc_core_eval brand_relation_brands cenv env (nnrc_to_nnrc_base e1)
                   = Some (dcoll l) ->
                   forall x, In x l -> data_type x τ₁)
          by (intros l evl; exact (dcoll_wt l τ₁ τcenv τenv cenv env _ tcenv tenv T1 evl)).
        unfold nnrc_eval; simpl.
        destruct (nnrc_core_eval brand_relation_brands cenv env (nnrc_to_nnrc_base e1))
          as [ [ | | | | | l | | | | | ] | ]; trivial.
        specialize (elements l eq_refl).
        set (F := fun d => nnrc_core_eval brand_relation_brands cenv ((y,d)::env)
                                          (nnrc_to_nnrc_base body)).
        set (R := fun d vf => drec (("key",d)::("val",vf)::nil)).
        assert (step: forall d, In d l ->
                   exists vf,
                     nnrc_core_eval brand_relation_brands cenv ((y,d)::env) (nnrc_to_nnrc_base f)
                     = Some vf
                     /\ nnrc_core_eval brand_relation_brands cenv ((y,d)::(p,R d vf)::env)
                                       (nnrc_to_nnrc_base body')
                        = F d).
        { intros d ind.
          destruct (typed_nnrc_yields_typed_data (τ:=σ) cenv ((y,d)::env) ((y,τ₁)::τenv) f tcenv)
            as [vf [evf _]].
          - apply Forall2_cons; [split; [reflexivity | exact (elements d ind)] | exact tenv].
          - exact tf.
          - exists vf; split; [exact evf | ].
            refine (nnrc_tabulate_split_eval brand_relation_brands cenv y allowed p _ (R d vf)
                      d vf env body _ _ _ ext nfb nbb evf _ nil (fun x => x) (fun x inx => inx)).
            intros l' nin; unfold nnrc_eval; simpl.
            rewrite lookp by exact nin; reflexivity. }
        clearbody F; clear elements T1 T2.
        (* [G] makes a record of the table, [K] is the body of the new loop *)
        assert (loops: forall G K,
                   (forall d vf,
                       nnrc_core_eval brand_relation_brands cenv ((y,d)::env) (nnrc_to_nnrc_base f)
                       = Some vf -> G d = Some (R d vf)) ->
                   (forall d vf,
                       K (R d vf)
                       = nnrc_core_eval brand_relation_brands cenv ((y,d)::(p,R d vf)::env)
                                        (nnrc_to_nnrc_base body')) ->
                   lift dcoll (lift_map F l)
                   = match lift dcoll (lift_map G l) with
                     | Some (dcoll c1) => lift dcoll (lift_map K c1)
                     | _ => None
                     end).
        { intros G K HG HK.
          assert (table: exists l', lift_map G l = Some l' /\ lift_map K l' = lift_map F l).
          { induction l as [ | d l IH]; [exists nil; split; reflexivity | ].
            destruct IH as [l' [E1 E2]]; [intros; apply step; right; assumption | ].
            destruct (step d (or_introl eq_refl)) as [vf [evf eb]].
            exists (R d vf :: l'); split; cbn [lift_map].
            - rewrite (HG d vf evf), E1; reflexivity.
            - rewrite HK, eb, E2; reflexivity. }
          destruct table as [l' [E1 E2]].
          rewrite E1; simpl; rewrite E2; reflexivity. }
        apply loops.
        + intros d vf evf; rewrite evf; simpl; dest_eqdec; [reflexivity | congruence].
        + intros d vf; simpl; dest_eqdec; [reflexivity | congruence].
    Qed.

    Lemma tfor_tabulate_inner_correctness allowed (e:nnrc) :
      tnnrc_rewrites_to e (tfor_tabulate_inner allowed e).
    Proof.
      destruct e as [ | | | | | |y e1 body | | | ]; try reflexivity.
      destruct e1 as [ |v | | | | | | | | ]; try reflexivity.
      unfold tfor_tabulate_inner.
      destruct (nnrc_tabulate_mem v allowed && negb (nnrc_tabulate_takeable y allowed nil body));
        [ | reflexivity].
      cbv zeta.
      remember (really_fresh_in nnrc_unshadow_sep "ttab$" nil (NNRCFor y (NNRCVar v) body)) as p
        eqn:fresh.
      destruct (really_fresh_is_really_fresh _ _ _ fresh) as [_ [nfree nbound]].
      destruct (nnrc_tabulate_split y allowed nil (NNRCUnop (OpDot "val") (NNRCVar p)) body)
        as [ [f body'] | ] eqn:ext; [ | reflexivity].
      exact (tfor_tabulate_arrow y (NNRCVar v) body allowed p f body' nfree nbound ext).
    Qed.
  End typing.

End NNRCTabulate.
