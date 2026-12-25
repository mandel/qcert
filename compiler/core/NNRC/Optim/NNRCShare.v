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

(** An expression that contains a loop and occurs twice is computed once:

    e   ~>   let s := E in e[s / E]

    NNRC typing is not unique (the empty bag has many types), so two
    occurrences of [E] may be typed at two different types in [e], and no type
    of [s] fits both. Only "rigid" expressions, whose type is determined by the
    types of their free variables, are shared. *)

Require Import String.
Require Import List.
Require Import Bool.
Require Import Arith.
Require Import ZArith.
Require Import EquivDec.
Require Import Utils.
Require Import DataSystem.
Require Import cNNRCSystem.
Require Import NNRCSystem.
Require Import cNNRCVars.
Require Import cNNRCShadow.
Require Import TNNRCEq.
Require Import NNRCShadow.
Require Import TNNRCShadow.
Require Import NNRCRewriteUtil.

Section NNRCShare.

  (** ** Rigid expressions *)
  Section rigid.
    Context {fruntime:foreign_runtime}.

    (** The type of the result does not depend on the operand. *)
    Definition nnrc_share_fixed_unop (u:unary_op) : bool :=
      match u with
      | OpNeg | OpToString | OpToText | OpLength | OpSubstring _ _ | OpLike _
      | OpBrand _ | OpCast _ | OpCount | OpNatUnary _ | OpNatSum | OpNatMin
      | OpNatMax | OpNatMean | OpFloatOfNat | OpFloatUnary _ | OpFloatTruncate
      | OpFloatSum | OpFloatMean | OpFloatBagMin | OpFloatBagMax => true
      | _ => false
      end.

    (** The type of the result is determined by the type of the operand. *)
    Definition nnrc_share_det_unop (u:unary_op) : bool :=
      match u with
      | OpIdentity | OpRec _ | OpDot _ | OpRecRemove _ | OpRecProject _ | OpBag
      | OpSingleton | OpFlatten | OpDistinct | OpOrderBy _ | OpUnbrand => true
      | _ => false
      end.

    Definition nnrc_share_fixed_binop (b:binary_op) : bool :=
      match b with
      | OpEqual | OpAnd | OpOr | OpLt | OpLe | OpContains | OpStringConcat
      | OpStringJoin | OpNatBinary _ | OpFloatBinary _ | OpFloatCompare _ => true
      | _ => false
      end.

    (** The type of the result is determined by the type of the first operand. *)
    Definition nnrc_share_det_left_binop (b:binary_op) : bool :=
      match b with
      | OpBagUnion | OpBagDiff | OpBagMin | OpBagMax | OpBagNth | OpBagLookup _ => true
      | _ => false
      end.

    (** The type of the result is determined by the types of both operands. *)
    Definition nnrc_share_det_both_binop (b:binary_op) : bool :=
      match b with
      | OpRecConcat | OpRecMerge => true
      | _ => false
      end.

    (** On core expressions; a group by is expanded first. *)
    Fixpoint nnrc_share_core_rigid (e:nnrc) : bool :=
      match e with
      | NNRCGetConstant _ | NNRCVar _ => true
      | NNRCConst _ => false
      | NNRCUnop u e1 =>
        nnrc_share_fixed_unop u
        || (nnrc_share_det_unop u && nnrc_share_core_rigid e1)
      | NNRCBinop b e1 e2 =>
        nnrc_share_fixed_binop b
        || (nnrc_share_det_left_binop b && nnrc_share_core_rigid e1)
        || (nnrc_share_det_both_binop b
            && nnrc_share_core_rigid e1 && nnrc_share_core_rigid e2)
      | NNRCLet _ e1 e2 | NNRCFor _ e1 e2 =>
        nnrc_share_core_rigid e1 && nnrc_share_core_rigid e2
      | NNRCIf _ e2 e3 => nnrc_share_core_rigid e2 || nnrc_share_core_rigid e3
      | NNRCEither e0 _ e1 _ e2 =>
        nnrc_share_core_rigid e0
        && (nnrc_share_core_rigid e1 || nnrc_share_core_rigid e2)
      | NNRCGroupBy _ _ _ => false
      end.

    Definition nnrc_share_rigid (e:nnrc) : bool :=
      nnrc_share_core_rigid (nnrc_to_nnrc_base e).
  End rigid.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Definition nnrc_share_mem (x:var) (l:list var) : bool :=
      if in_dec string_dec x l then true else false.

    (** The number of occurrences of [E] in [e] that are not under a binder of
        a free variable of [E]. The operand of a group by is not entered. *)
    Fixpoint nnrc_share_count (E e:nnrc) : nat :=
      if e == E then 1
      else
        match e with
        | NNRCUnop _ e1 => nnrc_share_count E e1
        | NNRCBinop _ e1 e2 => nnrc_share_count E e1 + nnrc_share_count E e2
        | NNRCLet x e1 e2 | NNRCFor x e1 e2 =>
          nnrc_share_count E e1
          + (if nnrc_share_mem x (nnrc_free_vars E) then 0 else nnrc_share_count E e2)
        | NNRCIf e1 e2 e3 =>
          nnrc_share_count E e1 + nnrc_share_count E e2 + nnrc_share_count E e3
        | NNRCEither e0 x1 e1 x2 e2 =>
          nnrc_share_count E e0
          + (if nnrc_share_mem x1 (nnrc_free_vars E) then 0 else nnrc_share_count E e1)
          + (if nnrc_share_mem x2 (nnrc_free_vars E) then 0 else nnrc_share_count E e2)
        | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ | NNRCGroupBy _ _ _ => 0
        end.

    (** The same occurrences are replaced by the variable [s]. *)
    Fixpoint nnrc_share_replace (s:var) (E e:nnrc) : nnrc :=
      if e == E then NNRCVar s
      else
        match e with
        | NNRCUnop u e1 => NNRCUnop u (nnrc_share_replace s E e1)
        | NNRCBinop b e1 e2 =>
          NNRCBinop b (nnrc_share_replace s E e1) (nnrc_share_replace s E e2)
        | NNRCLet x e1 e2 =>
          NNRCLet x (nnrc_share_replace s E e1)
                  (if nnrc_share_mem x (nnrc_free_vars E) then e2
                   else nnrc_share_replace s E e2)
        | NNRCFor x e1 e2 =>
          NNRCFor x (nnrc_share_replace s E e1)
                  (if nnrc_share_mem x (nnrc_free_vars E) then e2
                   else nnrc_share_replace s E e2)
        | NNRCIf e1 e2 e3 =>
          NNRCIf (nnrc_share_replace s E e1) (nnrc_share_replace s E e2)
                 (nnrc_share_replace s E e3)
        | NNRCEither e0 x1 e1 x2 e2 =>
          NNRCEither (nnrc_share_replace s E e0)
                     x1 (if nnrc_share_mem x1 (nnrc_free_vars E) then e1
                         else nnrc_share_replace s E e1)
                     x2 (if nnrc_share_mem x2 (nnrc_free_vars E) then e2
                         else nnrc_share_replace s E e2)
        | NNRCGetConstant _ | NNRCVar _ | NNRCConst _ | NNRCGroupBy _ _ _ => e
        end.

    (** A loop, possibly under unary operators. *)
    Fixpoint nnrc_share_loopish (e:nnrc) : bool :=
      match e with
      | NNRCFor _ _ _ | NNRCGroupBy _ _ _ => true
      | NNRCUnop _ e1 => nnrc_share_loopish e1
      | _ => false
      end.

    (** The sub-expressions that contain a loop, use no variable of [bound],
        and are in a position that is always evaluated; the outermost first. *)
    Fixpoint nnrc_share_candidates (bound:list var) (e:nnrc) : list nnrc :=
      (if nnrc_share_loopish e
          && forallb (fun x => negb (nnrc_share_mem x bound)) (nnrc_free_vars e)
       then e :: nil else nil)
      ++ match e with
         | NNRCUnop _ e1 => nnrc_share_candidates bound e1
         | NNRCBinop _ e1 e2 =>
           nnrc_share_candidates bound e1 ++ nnrc_share_candidates bound e2
         | NNRCLet x e1 e2 =>
           nnrc_share_candidates bound e1 ++ nnrc_share_candidates (x::bound) e2
         | NNRCFor _ e1 _ => nnrc_share_candidates bound e1
         | NNRCIf e1 _ _ => nnrc_share_candidates bound e1
         | NNRCEither e0 _ _ _ _ => nnrc_share_candidates bound e0
         | _ => nil
         end.

    Definition tshare_loop_fun (e:nnrc) : nnrc :=
      match find (fun c => nnrc_share_rigid c && Nat.leb 2 (nnrc_share_count c e))
                 (nnrc_share_candidates nil e) with
      | Some E =>
        let s := really_fresh_in nnrc_unshadow_sep "tshare$" nil e in
        NNRCLet s E (nnrc_share_replace s E e)
      | None => e
      end.
  End rewrite.

  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Let dot (a x:string) : nnrc := NNRCUnop (OpDot a) (NNRCVar x).
    Let row : nnrc :=
      NNRCBinop OpRecConcat (NNRCUnop (OpRec "a") (dot "a" "x"))
                (NNRCUnop (OpRec "b") (dot "b" "x")).
    (* group by a over (for x in T do [a: x.a, b: x.b]) *)
    Let G : nnrc :=
      NNRCGroupBy "partition" ("a"::nil) (NNRCFor "x" (NNRCGetConstant "T") row).
    Let s : nnrc := NNRCVar "tshare$".
    Let body (a b:var) : nnrc := NNRCBinop OpBagUnion (NNRCVar a) (NNRCVar b).

    Example tshare_loop_fun_groupby :
      tshare_loop_fun (NNRCLet "a" G (NNRCLet "b" G (body "a" "b")))
      = NNRCLet "tshare$" G (NNRCLet "a" s (NNRCLet "b" s (body "a" "b"))).
    Proof. vm_compute; reflexivity. Qed.

    (* flatten (for g in G do if g.a = 1 then {g.a} else {}) *)
    Let F (g:nnrc) : nnrc :=
      NNRCUnop OpFlatten
               (NNRCFor "g" g
                        (NNRCIf (NNRCBinop OpEqual (dot "a" "g") (NNRCConst (dnat 1%Z)))
                                (NNRCUnop OpBag (dot "a" "g"))
                                (NNRCConst (dcoll nil)))).
    Let guard (e:nnrc) : nnrc :=
      NNRCUnop OpNeg (NNRCBinop OpLe (NNRCUnop OpCount e) (NNRCConst (dnat 0%Z))).

    Example tshare_loop_fun_guard :
      tshare_loop_fun
        (NNRCIf (guard (F G)) (NNRCLet "t" (F G) (NNRCVar "t")) (NNRCConst (dcoll nil)))
      = NNRCLet "tshare$" (F G)
                (NNRCIf (guard s) (NNRCLet "t" s (NNRCVar "t")) (NNRCConst (dcoll nil))).
    Proof. vm_compute; reflexivity. Qed.

    Let loop : nnrc := NNRCFor "x" (NNRCGetConstant "T") (dot "a" "x").

    (* an occurrence inside of the body of a loop *)
    Example tshare_loop_fun_in_loop :
      tshare_loop_fun
        (NNRCLet "a" loop (NNRCFor "y" (NNRCGetConstant "U")
                                   (NNRCBinop OpContains (NNRCVar "y") loop)))
      = NNRCLet "tshare$" loop
                (NNRCLet "a" s (NNRCFor "y" (NNRCGetConstant "U")
                                        (NNRCBinop OpContains (NNRCVar "y") s))).
    Proof. vm_compute; reflexivity. Qed.

    (* the second occurrence is under a binder of a free variable *)
    Example tshare_loop_fun_captured :
      let l := NNRCFor "x" (NNRCVar "v") (dot "a" "x") in
      let e := NNRCLet "a" l (NNRCFor "v" (NNRCGetConstant "U") l) in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* not rigid: the elements are built from a constant *)
    Example tshare_loop_fun_const :
      let l := NNRCFor "x" (NNRCGetConstant "T") (NNRCConst (dnat 1%Z)) in
      let e := NNRCLet "a" l (NNRCLet "b" l (body "a" "b")) in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* not rigid: a left value *)
    Example tshare_loop_fun_left :
      let l := NNRCFor "x" (NNRCGetConstant "T") (NNRCUnop OpLeft (NNRCVar "x")) in
      let e := NNRCLet "a" l (NNRCLet "b" l (body "a" "b")) in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* a single occurrence *)
    Example tshare_loop_fun_once :
      let e := NNRCLet "a" loop (NNRCVar "a") in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* no occurrence is always evaluated *)
    Example tshare_loop_fun_branches :
      let e := NNRCIf (NNRCVar "c") loop loop in
      tshare_loop_fun e = e.
    Proof. vm_compute; reflexivity. Qed.

    (* the outermost duplicated expression is taken *)
    Example tshare_loop_fun_outermost :
      let c := NNRCUnop OpCount loop in
      tshare_loop_fun (NNRCBinop OpEqual c c) = NNRCLet "tshare$" c (NNRCBinop OpEqual s s).
    Proof. vm_compute; reflexivity. Qed.

    Example tshare_loop_fun_idempotent :
      let e := NNRCLet "a" G (NNRCLet "b" G (body "a" "b")) in
      tshare_loop_fun (tshare_loop_fun e) = tshare_loop_fun e.
    Proof. vm_compute; reflexivity. Qed.

    (* a group by of records of field reads over an indexed lookup is rigid *)
    Example nnrc_share_rigid_groupby :
      nnrc_share_rigid
        (NNRCGroupBy "partition" ("a"::nil)
                     (NNRCFor "x" (NNRCBinop (OpBagLookup "k") (NNRCGetConstant "T") (NNRCVar "v"))
                              row))
      = true.
    Proof. vm_compute; reflexivity. Qed.

    Example nnrc_share_rigid_left :
      nnrc_share_rigid (NNRCUnop OpLeft (NNRCVar "x")) = false.
    Proof. reflexivity. Qed.
  End examples.

  (** ** Evaluation *)
  Section eval.
    Context {fruntime:foreign_runtime}.

    (** Under a binder of [x] the variable [s], bound to the value of [E], can
        be added to the environment. *)
    Lemma nnrc_share_replace_eval h cenv s E d e :
      ~ In s (nnrc_free_vars e) ->
      ~ In s (nnrc_bound_vars e) ->
      forall env,
        @nnrc_eval _ h cenv env E = Some d ->
        @nnrc_eval _ h cenv ((s,d)::env) (nnrc_share_replace s E e)
        = @nnrc_eval _ h cenv env e.
    Proof.
      assert (drop: forall a env, ~ In s (nnrc_free_vars a) ->
                 @nnrc_eval _ h cenv ((s,d)::env) a = @nnrc_eval _ h cenv env a)
        by (intros a env nin; exact (nnrc_eval_remove_free_env nil s d env a nin)).
      (* the body of a binder *)
      assert (under: forall x a,
                 x <> s ->
                 ~ In s (nnrc_free_vars a) ->
                 (forall env,
                     @nnrc_eval _ h cenv env E = Some d ->
                     @nnrc_eval _ h cenv ((s,d)::env) (nnrc_share_replace s E a)
                     = @nnrc_eval _ h cenv env a) ->
                 forall v env,
                   @nnrc_eval _ h cenv env E = Some d ->
                   @nnrc_eval _ h cenv ((x,v)::(s,d)::env)
                              (if nnrc_share_mem x (nnrc_free_vars E) then a
                               else nnrc_share_replace s E a)
                   = @nnrc_eval _ h cenv ((x,v)::env) a).
      { intros x a neq nin IH v env evE.
        rewrite (nnrc_eval_swap_neq nil x v s d env _ neq); simpl app.
        unfold nnrc_share_mem; destruct (in_dec string_dec x (nnrc_free_vars E)) as [ | nfx].
        - apply drop; exact nin.
        - apply IH.
          rewrite <- evE.
          exact (nnrc_eval_remove_free_env nil x v env E nfx). }
      induction e; intros nfree nbound env evE; cbn [nnrc_share_replace];
        match goal with
        | |- context [match ?c with left _ => NNRCVar s | right _ => _ end] =>
          destruct c as [eqE | _]
        end;
        try (rewrite eqE, evE; unfold nnrc_eval; simpl;
             match goal with
             | |- context [if ?c then _ else _] => destruct c; [reflexivity | congruence]
             end);
        try (apply drop; exact nfree);
        simpl in nfree, nbound;
        repeat rewrite in_app_iff in nfree;
        repeat (rewrite in_app_iff in nbound || simpl in nbound).
      - (* binop *)
        specialize (IHe1 ltac:(tauto) ltac:(tauto) env evE).
        specialize (IHe2 ltac:(tauto) ltac:(tauto) env evE).
        unfold nnrc_eval in *; simpl; rewrite IHe1, IHe2; reflexivity.
      - (* unop *)
        specialize (IHe nfree nbound env evE).
        unfold nnrc_eval in *; simpl; rewrite IHe; reflexivity.
      - (* let *)
        assert (neq: v <> s) by tauto.
        assert (nin2: ~ In s (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; congruence).
        specialize (IHe1 ltac:(tauto) ltac:(tauto) env evE).
        pose proof (fun w => under v e2 neq nin2 (IHe2 nin2 ltac:(tauto)) w env evE) as B.
        unfold nnrc_eval in *; simpl; rewrite IHe1.
        destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1)); [apply B | reflexivity].
      - (* for *)
        assert (neq: v <> s) by tauto.
        assert (nin2: ~ In s (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; congruence).
        specialize (IHe1 ltac:(tauto) ltac:(tauto) env evE).
        pose proof (fun w => under v e2 neq nin2 (IHe2 nin2 ltac:(tauto)) w env evE) as B.
        unfold nnrc_eval in *; simpl; rewrite IHe1.
        destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1))
          as [ [ | | | | | l | | | | | ] | ]; trivial.
        f_equal; apply lift_map_ext; intros w _; apply B.
      - (* if *)
        specialize (IHe1 ltac:(tauto) ltac:(tauto) env evE).
        specialize (IHe2 ltac:(tauto) ltac:(tauto) env evE).
        specialize (IHe3 ltac:(tauto) ltac:(tauto) env evE).
        unfold nnrc_eval in *; simpl; rewrite IHe1, IHe2, IHe3; reflexivity.
      - (* either *)
        assert (neq1: v <> s) by tauto.
        assert (neq2: v0 <> s) by tauto.
        assert (nin2: ~ In s (nnrc_free_vars e2))
          by (intro; apply nfree; right; left; apply remove_in_neq; congruence).
        assert (nin3: ~ In s (nnrc_free_vars e3))
          by (intro; apply nfree; right; right; apply remove_in_neq; congruence).
        specialize (IHe1 ltac:(tauto) ltac:(tauto) env evE).
        pose proof (fun w => under v e2 neq1 nin2 (IHe2 nin2 ltac:(tauto)) w env evE) as B2.
        pose proof (fun w => under v0 e3 neq2 nin3 (IHe3 nin3 ltac:(tauto)) w env evE) as B3.
        unfold nnrc_eval in *; simpl; rewrite IHe1.
        destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base e1))
          as [ [ | | | | | | | | | | ] | ]; trivial.
    Qed.
  End eval.

  (** ** Typing *)
  Section typing.
    Context {m:basic_model}.
    Local Open Scope list_scope.

    Lemma nnrc_share_fixed_unop_unique u τ₁ τ₂ τ₁' τ₂' :
      nnrc_share_fixed_unop u = true ->
      unary_op_type u τ₁ τ₁' -> unary_op_type u τ₂ τ₂' -> τ₁' = τ₂'.
    Proof.
      intros fixed typ1 typ2.
      destruct u; simpl in fixed; try discriminate;
        inversion typ1; subst; inversion typ2; subst; reflexivity.
    Qed.

    Lemma nnrc_share_det_unop_unique u τ τ₁ τ₂ :
      nnrc_share_det_unop u = true ->
      unary_op_type u τ τ₁ -> unary_op_type u τ τ₂ -> τ₁ = τ₂.
    Proof.
      intros det typ1 typ2.
      destruct u; simpl in det; try discriminate;
        inversion typ1; subst; inversion typ2; subst.
      all: repeat match goal with
                  | H : map _ _ = map _ _ |- _ => apply map_rtype_fequal in H
                  | H : proj1_sig _ = proj1_sig _ |- _ => apply rtype_fequal in H
                  end;
        subst; try (apply rtype_fequal; reflexivity); try congruence.
      (* unbrand: the brands are equal up to their canonical form *)
      rewrite <- (brands_type_of_canon bs), <- (brands_type_of_canon bs0); congruence.
    Qed.

    Lemma nnrc_share_fixed_binop_unique b a₁ a₂ b₁ b₂ τ₁ τ₂ :
      nnrc_share_fixed_binop b = true ->
      binary_op_type b a₁ a₂ τ₁ -> binary_op_type b b₁ b₂ τ₂ -> τ₁ = τ₂.
    Proof.
      intros fixed typ1 typ2.
      destruct b; simpl in fixed; try discriminate;
        inversion typ1; subst; inversion typ2; subst; reflexivity.
    Qed.

    Lemma nnrc_share_det_left_binop_unique b a a₁ a₂ τ₁ τ₂ :
      nnrc_share_det_left_binop b = true ->
      binary_op_type b a a₁ τ₁ -> binary_op_type b a a₂ τ₂ -> τ₁ = τ₂.
    Proof.
      intros det typ1 typ2.
      destruct b; simpl in det; try discriminate;
        inversion typ1; subst; inversion typ2; subst;
          repeat match goal with
                 | H : proj1_sig _ = proj1_sig _ |- _ => apply rtype_fequal in H
                 end;
          subst; try (apply rtype_fequal; simpl; congruence); try congruence.
    Qed.

    Lemma nnrc_share_det_both_binop_unique b a₁ a₂ τ₁ τ₂ :
      nnrc_share_det_both_binop b = true ->
      binary_op_type b a₁ a₂ τ₁ -> binary_op_type b a₁ a₂ τ₂ -> τ₁ = τ₂.
    Proof.
      intros det typ1 typ2.
      destruct b; simpl in det; try discriminate;
        inversion typ1; subst; inversion typ2; subst;
          repeat match goal with
                 | H : map _ _ = map _ _ |- _ => apply map_rtype_fequal in H
                 end;
          subst; try (apply rtype_fequal; reflexivity); try congruence.
      all: match goal with
           | H1 : merge_bindings ?a ?b = Some _, H2 : merge_bindings ?a ?b = Some _ |- _ =>
             rewrite H1 in H2; inversion H2; subst
           end;
        apply rtype_fequal; reflexivity.
    Qed.

    (** A rigid expression has at most one type. *)
    Lemma nnrc_share_core_rigid_unique e :
      nnrc_share_core_rigid e = true ->
      forall τc Γ τ₁ τ₂,
        nnrc_core_type τc Γ e τ₁ -> nnrc_core_type τc Γ e τ₂ -> τ₁ = τ₂.
    Proof.
      induction e; simpl; intros rigid τc Γ t1 t2 typ1 typ2;
        try discriminate; inversion typ1; subst; inversion typ2; subst;
          try congruence.
      - (* binop *)
        apply orb_prop in rigid; destruct rigid as [rigid | rigid];
          [apply orb_prop in rigid; destruct rigid as [rigid | rigid] | ].
        + eapply nnrc_share_fixed_binop_unique; eauto.
        + apply andb_prop in rigid; destruct rigid as [det r1].
          match goal with
          | H1 : nnrc_core_type _ _ e1 ?a, H2 : nnrc_core_type _ _ e1 ?c |- _ =>
            assert (c = a) by (eapply IHe1; eauto); subst
          end.
          eapply nnrc_share_det_left_binop_unique; eauto.
        + apply andb_prop in rigid; destruct rigid as [rigid r2].
          apply andb_prop in rigid; destruct rigid as [det r1].
          match goal with
          | H1 : nnrc_core_type _ _ e1 ?a, H2 : nnrc_core_type _ _ e1 ?c |- _ =>
            assert (c = a) by (eapply IHe1; eauto); subst
          end.
          match goal with
          | H1 : nnrc_core_type _ _ e2 ?a, H2 : nnrc_core_type _ _ e2 ?c |- _ =>
            assert (c = a) by (eapply IHe2; eauto); subst
          end.
          eapply nnrc_share_det_both_binop_unique; eauto.
      - (* unop *)
        apply orb_prop in rigid; destruct rigid as [fixed | rigid].
        + eapply nnrc_share_fixed_unop_unique; eauto.
        + apply andb_prop in rigid; destruct rigid as [det r].
          match goal with
          | H1 : nnrc_core_type _ _ e ?a, H2 : nnrc_core_type _ _ e ?c |- _ =>
            assert (c = a) by (eapply IHe; eauto); subst
          end.
          eapply nnrc_share_det_unop_unique; eauto.
      - (* let *)
        apply andb_prop in rigid; destruct rigid as [r1 r2].
        match goal with
        | H1 : nnrc_core_type _ _ e1 ?a, H2 : nnrc_core_type _ _ e1 ?c |- _ =>
          assert (c = a) by (eapply IHe1; eauto); subst
        end.
        eapply IHe2; eauto.
      - (* for *)
        apply andb_prop in rigid; destruct rigid as [r1 r2].
        match goal with
        | H1 : nnrc_core_type _ _ e1 (Coll ?a), H2 : nnrc_core_type _ _ e1 (Coll ?c) |- _ =>
          assert (Q : Coll c = Coll a) by (eapply IHe1; eauto);
            apply (f_equal (@proj1_sig _ _)) in Q; simpl in Q; inversion Q as [Q'];
            apply rtype_fequal in Q'; subst
        end.
        f_equal; eapply IHe2; eauto.
      - (* if *)
        apply orb_prop in rigid; destruct rigid as [r | r];
          [eapply IHe2 | eapply IHe3]; eauto.
      - (* either *)
        apply andb_prop in rigid; destruct rigid as [r0 rigid].
        match goal with
        | H1 : nnrc_core_type _ _ e1 (Either ?a ?b), H2 : nnrc_core_type _ _ e1 (Either ?c ?d) |- _ =>
          assert (Q : Either c d = Either a b) by (eapply IHe1; eauto);
            apply (f_equal (@proj1_sig _ _)) in Q; simpl in Q; inversion Q as [[Q1 Q2]];
            apply rtype_fequal in Q1; apply rtype_fequal in Q2; subst
        end.
        apply orb_prop in rigid; destruct rigid as [r | r];
          [eapply IHe2 | eapply IHe3]; eauto.
    Qed.

    Lemma nnrc_share_rigid_unique τc Γ E τ₁ τ₂ :
      nnrc_share_rigid E = true ->
      nnrc_type τc Γ E τ₁ -> nnrc_type τc Γ E τ₂ -> τ₁ = τ₂.
    Proof.
      intros rigid typ1 typ2.
      exact (nnrc_share_core_rigid_unique _ rigid τc Γ τ₁ τ₂ typ1 typ2).
    Qed.

    (** A binder of a variable that is not free in [E] does not change the
        types of [E]. *)
    Lemma nnrc_share_type_under τc Γ x τx E τ :
      nnrc_share_mem x (nnrc_free_vars E) = false ->
      nnrc_type τc ((x,τx)::Γ) E τ -> nnrc_type τc Γ E τ.
    Proof.
      unfold nnrc_share_mem; destruct (in_dec string_dec x (nnrc_free_vars E)) as [ | nin];
        [discriminate | intros _ typ].
      exact (proj1 (nnrc_type_remove_free_env nil x τx Γ E τ nin) typ).
    Qed.

    (** An occurrence gives a type to [E]. *)
    Lemma nnrc_share_count_typed τc E e :
      nnrc_share_count E e <> 0%nat ->
      forall Γ τ, nnrc_type τc Γ e τ -> exists τE, nnrc_type τc Γ E τE.
    Proof.
      induction e; intros count Γ τ typ; cbn [nnrc_share_count] in count;
        match type of count with
        | context [match ?c with left _ => 1%nat | right _ => _ end] =>
          destruct c as [eqE | _]
        end;
        try (rewrite eqE in typ; exists τ; exact typ);
        try congruence;
        unfold nnrc_type in typ; simpl in typ; inversion typ; subst.
      - (* binop *)
        destruct (Nat.eq_dec (nnrc_share_count E e1) 0) as [z | nz];
          [eapply IHe2 | eapply IHe1]; eauto.
        rewrite z in count; exact count.
      - (* unop *)
        eapply IHe; eauto.
      - (* let *)
        destruct (Nat.eq_dec (nnrc_share_count E e1) 0) as [z | nz]; [ | eapply IHe1; eauto].
        rewrite z in count; simpl in count.
        destruct (nnrc_share_mem v (nnrc_free_vars E)) eqn:fv; [congruence | ].
        match goal with H : nnrc_core_type _ (_::_) _ _ |- _ =>
          destruct (IHe2 count _ _ H) as [τE tE] end.
        exists τE; eapply nnrc_share_type_under; eauto.
      - (* for *)
        destruct (Nat.eq_dec (nnrc_share_count E e1) 0) as [z | nz]; [ | eapply IHe1; eauto].
        rewrite z in count; simpl in count.
        destruct (nnrc_share_mem v (nnrc_free_vars E)) eqn:fv; [congruence | ].
        match goal with H : nnrc_core_type _ (_::_) _ _ |- _ =>
          destruct (IHe2 count _ _ H) as [τE tE] end.
        exists τE; eapply nnrc_share_type_under; eauto.
      - (* if *)
        destruct (Nat.eq_dec (nnrc_share_count E e1) 0) as [z1 | nz]; [ | eapply IHe1; eauto].
        destruct (Nat.eq_dec (nnrc_share_count E e2) 0) as [z2 | nz]; [ | eapply IHe2; eauto].
        rewrite z1, z2 in count; simpl in count.
        eapply IHe3; eauto.
      - (* either *)
        destruct (Nat.eq_dec (nnrc_share_count E e1) 0) as [z1 | nz]; [ | eapply IHe1; eauto].
        rewrite z1 in count; simpl in count.
        destruct (nnrc_share_mem v (nnrc_free_vars E)) eqn:fv1;
          [ | destruct (Nat.eq_dec (nnrc_share_count E e2) 0) as [z2 | nz]].
        + simpl in count.
          destruct (nnrc_share_mem v0 (nnrc_free_vars E)) eqn:fv2; [congruence | ].
          match goal with H : nnrc_core_type _ (_::_) (nnrc_to_nnrc_base e3) _ |- _ =>
            destruct (IHe3 count _ _ H) as [τE tE] end.
          exists τE; eapply nnrc_share_type_under; eauto.
        + rewrite z2 in count; simpl in count.
          destruct (nnrc_share_mem v0 (nnrc_free_vars E)) eqn:fv2; [congruence | ].
          match goal with H : nnrc_core_type _ (_::_) (nnrc_to_nnrc_base e3) _ |- _ =>
            destruct (IHe3 count _ _ H) as [τE tE] end.
          exists τE; eapply nnrc_share_type_under; eauto.
        + match goal with H : nnrc_core_type _ (_::_) (nnrc_to_nnrc_base e2) _ |- _ =>
            destruct (IHe2 nz _ _ H) as [τE tE] end.
          exists τE; eapply nnrc_share_type_under; eauto.
    Qed.

    (** If [τE] is the only type of [E], the replacement keeps the type. *)
    Lemma nnrc_share_replace_type τc s E τE e :
      ~ In s (nnrc_free_vars e) ->
      ~ In s (nnrc_bound_vars e) ->
      forall Γ τ,
        (forall τ', nnrc_type τc Γ E τ' -> τ' = τE) ->
        nnrc_type τc Γ e τ ->
        nnrc_type τc ((s,τE)::Γ) (nnrc_share_replace s E e) τ.
    Proof.
      assert (weak: forall a Γ τ, ~ In s (nnrc_free_vars a) ->
                 nnrc_type τc Γ a τ -> nnrc_type τc ((s,τE)::Γ) a τ)
        by (intros a Γ τ nin typ;
            exact (proj2 (nnrc_type_remove_free_env nil s τE Γ a τ nin) typ)).
      (* the body of a binder *)
      assert (under: forall x a,
                 x <> s ->
                 ~ In s (nnrc_free_vars a) ->
                 (forall Γ τ,
                     (forall τ', nnrc_type τc Γ E τ' -> τ' = τE) ->
                     nnrc_type τc Γ a τ ->
                     nnrc_type τc ((s,τE)::Γ) (nnrc_share_replace s E a) τ) ->
                 forall τx Γ τ,
                   (forall τ', nnrc_type τc Γ E τ' -> τ' = τE) ->
                   nnrc_type τc ((x,τx)::Γ) a τ ->
                   nnrc_type τc ((x,τx)::(s,τE)::Γ)
                             (if nnrc_share_mem x (nnrc_free_vars E)
                              then a
                              else nnrc_share_replace s E a) τ).
      { intros x a neq nin IH τx Γ τ uniq typ.
        apply (proj2 (nnrc_type_swap_neq nil x τx s τE Γ _ τ neq)); simpl app.
        destruct (nnrc_share_mem x (nnrc_free_vars E)) eqn:fv.
        - apply weak; assumption.
        - apply IH; [ | exact typ].
          intros τ' typ'; apply uniq; eapply nnrc_share_type_under; eauto. }
      induction e; intros nfree nbound Γ τ uniq typ; cbn [nnrc_share_replace];
        match goal with
        | |- context [match ?c with left _ => NNRCVar s | right _ => _ end] =>
          destruct c as [eqE | _]
        end;
        try (rewrite eqE in typ; rewrite (uniq _ typ);
             unfold nnrc_type; simpl; apply type_cNNRCVar; simpl;
             match goal with
             | |- context [if ?c then _ else _] => destruct c; [reflexivity | congruence]
             end);
        try (apply weak; assumption);
        simpl in nfree, nbound;
        repeat rewrite in_app_iff in nfree;
        repeat (rewrite in_app_iff in nbound || simpl in nbound);
        unfold nnrc_type in typ; simpl in typ; inversion typ; subst.
      - (* binop *)
        specialize (IHe1 ltac:(tauto) ltac:(tauto)).
        specialize (IHe2 ltac:(tauto) ltac:(tauto)).
        unfold nnrc_type in *; simpl; econstructor; eauto.
      - (* unop *)
        specialize (IHe nfree nbound).
        unfold nnrc_type in *; simpl; econstructor; eauto.
      - (* let *)
        assert (neq: v <> s) by tauto.
        assert (nin2: ~ In s (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; congruence).
        specialize (IHe1 ltac:(tauto) ltac:(tauto)).
        unfold nnrc_type in *; simpl; econstructor.
        + apply IHe1; eauto.
        + apply (under v e2 neq nin2 (IHe2 nin2 ltac:(tauto))); assumption.
      - (* for *)
        assert (neq: v <> s) by tauto.
        assert (nin2: ~ In s (nnrc_free_vars e2))
          by (intro; apply nfree; right; apply remove_in_neq; congruence).
        specialize (IHe1 ltac:(tauto) ltac:(tauto)).
        unfold nnrc_type in *; simpl; econstructor.
        + apply IHe1; eauto.
        + apply (under v e2 neq nin2 (IHe2 nin2 ltac:(tauto))); assumption.
      - (* if *)
        specialize (IHe1 ltac:(tauto) ltac:(tauto)).
        specialize (IHe2 ltac:(tauto) ltac:(tauto)).
        specialize (IHe3 ltac:(tauto) ltac:(tauto)).
        unfold nnrc_type in *; simpl; econstructor.
        + apply IHe1; eauto.
        + apply IHe2; eauto.
        + apply IHe3; eauto.
      - (* either *)
        assert (neq1: v <> s) by tauto.
        assert (neq2: v0 <> s) by tauto.
        assert (nin2: ~ In s (nnrc_free_vars e2))
          by (intro; apply nfree; right; left; apply remove_in_neq; congruence).
        assert (nin3: ~ In s (nnrc_free_vars e3))
          by (intro; apply nfree; right; right; apply remove_in_neq; congruence).
        specialize (IHe1 ltac:(tauto) ltac:(tauto)).
        unfold nnrc_type in *; simpl; econstructor.
        + apply IHe1; eauto.
        + apply (under v e2 neq1 nin2 (IHe2 nin2 ltac:(tauto))); assumption.
        + apply (under v0 e3 neq2 nin3 (IHe3 nin3 ltac:(tauto))); assumption.
    Qed.

    Lemma tshare_loop_arrow (E e:nnrc) (s:var) :
      nnrc_share_rigid E = true -> nnrc_share_count E e <> 0%nat ->
      ~ In s (nnrc_free_vars e) -> ~ In s (nnrc_bound_vars e) ->
      tnnrc_rewrites_to e (NNRCLet s E (nnrc_share_replace s E e)).
    Proof.
      intros rigid count nfree nbound τcenv τenv τout typ.
      destruct (nnrc_share_count_typed τcenv E e count τenv τout typ) as [τE tE].
      split.
      - assert (uniq: forall τ', nnrc_type τcenv τenv E τ' -> τ' = τE)
          by (intros τ' typ'; exact (nnrc_share_rigid_unique _ _ _ _ _ rigid typ' tE)).
        pose proof (nnrc_share_replace_type τcenv s E τE e nfree nbound τenv τout uniq typ) as tr.
        unfold nnrc_type in *; simpl; econstructor; eauto.
      - intros cenv env tcenv tenv.
        destruct (typed_nnrc_yields_typed_data cenv env τenv E tcenv tenv tE) as [d [evE _]].
        pose proof (nnrc_share_replace_eval brand_relation_brands cenv s E d e
                                            nfree nbound env evE) as ev.
        unfold nnrc_eval in *; simpl; rewrite evE; symmetry; exact ev.
    Qed.

    Lemma tshare_loop_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tshare_loop_fun e).
    Proof.
      unfold tshare_loop_fun.
      destruct (find _ _) as [E | ] eqn:found; [ | reflexivity].
      apply find_some in found; destruct found as [_ found].
      apply andb_prop in found; destruct found as [rigid count].
      apply Nat.leb_le in count.
      cbv zeta.
      remember (really_fresh_in nnrc_unshadow_sep "tshare$"%string nil e) as s eqn:fresh.
      destruct (really_fresh_is_really_fresh _ _ _ fresh) as [_ [nfree nbound]].
      apply tshare_loop_arrow; trivial.
      intro z; rewrite z in count; inversion count.
    Qed.

  End typing.

End NNRCShare.
