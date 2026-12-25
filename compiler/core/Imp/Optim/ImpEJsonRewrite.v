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

(** Imp is a simpl imperative intermediate language. *)

Require Import String.
Require Import List.
Require Import Bool.
Require Import Arith.
Require Import ZArith.
Require Import Permutation.
Require Import Utils.
Require Import JsAst.JsNumber.
Require Import EJsonRuntime.
Require Import Imp.
Require Import ImpEJson.
Require Import ImpEJsonVars.
Require Import ImpEJsonEval.

Section ImpEJsonRewrite.
  Import ListNotations.

  Context {foreign_ejson_model:Set}.
  Context {fejson:foreign_ejson foreign_ejson_model}.
  Context {foreign_ejson_runtime_op : Set}.
  Context {fejruntime:foreign_ejson_runtime foreign_ejson_runtime_op}.

  Section ForLetRewrite.

    (* Rewriting functional for into imperative for loop is now isolated *)
    Definition imp_ejson_stmt_for_let_rewrite (stmt: @imp_ejson_stmt foreign_ejson_model foreign_ejson_runtime_op): imp_ejson_stmt :=
      match stmt with
      | ImpStmtFor v e s =>
        (**
              for(v in e) do s done
              (src) fresh in v::s
              ============================
              { let src = e;
                for(v in src) do s done }
         *)
        let avoid := v :: imp_ejson_stmt_free_vars s in
        let src_id := fresh_var "src" avoid in
        let src := ImpExprVar src_id in
        ImpStmtBlock
          [ (src_id, Some e) ]
          [ ImpStmtFor v src s ]
      | _ => stmt
      end.

  End ForLetRewrite.

  Section CorrectnessForLetRewrite.

    Lemma lookup_first_var A (i0 : A) (v:var) σ :
      lookup EquivDec.equiv_dec ((v, i0) :: σ) v = Some i0.
    Proof.
      simpl.
      destruct (EquivDec.equiv_dec v v); try congruence.
    Qed.

    (**
    Lemma imp_ejson_stmt_for_let_rewrite_correct h (σ : pd_jbindings) (stmt:imp_ejson_stmt) :
        imp_ejson_stmt_eval h stmt σ =
        imp_ejson_stmt_eval h (imp_ejson_stmt_for_let_rewrite stmt) σ.
    Proof.
      destruct stmt; try reflexivity.
      simpl.
      unfold ImpEval.imp_decls_eval; unfold olift; simpl.
      generalize (@ImpEval.imp_expr_eval (@imp_ejson_model foreign_ejson_model)
        (@imp_ejson_constant foreign_ejson_model) imp_ejson_op
        (@imp_ejson_runtime_op foreign_ejson_runtime_op)
        (@imp_ejson_model_normalize foreign_ejson_model)
        (@imp_ejson_runtime_eval foreign_ejson_model fejson foreign_ejson_runtime_op fejruntime h)
        (@imp_ejson_op_eval foreign_ejson_model) σ i); intros; clear i.
      destruct o; try reflexivity.
      rewrite lookup_first_var.
      destruct (imp_ejson_model_to_list i); try reflexivity.
      ...
     *)

  End CorrectnessForLetRewrite.

  Section ForRewrite.

    (* Rewriting functional for into imperative for loop is now isolated *)
    Definition imp_ejson_stmt_for_rewrite (stmt: @imp_ejson_stmt foreign_ejson_model foreign_ejson_runtime_op): imp_ejson_stmt :=
      match stmt with
      | ImpStmtFor v (ImpExprVar src_id) s =>
        (**
              for(v in vsrc) do s done // vsrc is variable
              vi fresh in s
              ============================
              for(i = 0 to length(vsrc)-1) do
                { let v = vsrc[i];
                  s }
              done
         *)
        let avoid := imp_ejson_stmt_free_vars stmt in
        let i_id := fresh_var "i" avoid in
        let avoid := i_id :: avoid in
        let i := ImpExprVar i_id in
        ImpStmtForRange
          i_id
          (ImpExprConst (cejbigint 0))
          (* XXX Use src.length - 1, consistent with semantic of 'for i1 to i2 do ... done' loop *)
          (ImpExprRuntimeCall
             EJsonRuntimeNatMinus [
               ImpExprRuntimeCall EJsonRuntimeArrayLength [ (ImpExprVar src_id) ]; ImpExprConst (cejbigint 1)
          ])
          (ImpStmtBlock
             [ (v, Some (ImpExprRuntimeCall EJsonRuntimeArrayAccess [ (ImpExprVar src_id); i ])) ]
             [ s ])
      | _ => stmt
      end.
  End ForRewrite.

  Section CorrectnessForRewrite.

    Lemma number_iterations A (l: list A):
      (ImpEval.nb_iter 0 (BinInt.Z.sub (BinInt.Z.of_nat (List.length l)) 1)) = length l.
    Proof.
      unfold ImpEval.nb_iter; simpl.
      induction (Datatypes.length l); [ simpl; reflexivity | ].
      rewrite BinInt.Z.sub_1_r.
      rewrite Znat.Nat2Z.inj_succ.
      rewrite <- BinInt.Zpred_succ.
      case n; [ simpl; reflexivity | ].
      intros.
      rewrite <- BinInt.Zminus_0_l_reverse.
      rewrite Znat.Nat2Z.id.
      simpl; reflexivity.
    Qed.

    Fixpoint list_n_nat {A} (n:nat) (l:list A) :=
      match n with
      | 0 => nil
      | S n' =>
        match l with
        | nil => nil
        | x :: l' => x :: (list_n_nat n' l')
        end
      end.

    Definition list_tail_n_nat {A} n (l: list A) :=
      List.rev (list_n_nat n (List.rev l)).

    (**
    Lemma imp_ejson_stmt_for_rewrite_correct h (σ : pd_jbindings) (stmt:imp_ejson_stmt) :
        imp_ejson_stmt_eval h stmt σ =
        imp_ejson_stmt_eval h (imp_ejson_stmt_for_rewrite stmt) σ.
    Proof.
      imp_stmt_cases (destruct stmt) Case; try reflexivity; intros.
      simpl.
      destruct i; try reflexivity; intros; simpl.
      destruct (@olift (option (@imp_ejson_model foreign_ejson_model))
        (@imp_ejson_model foreign_ejson_model)
        (fun x : option (@imp_ejson_model foreign_ejson_model) => x)
        (@lookup string (option (@imp_ejson_model foreign_ejson_model))
           (@EquivDec.equiv_dec string (@eq string) (@RelationClasses.eq_equivalence string)
              string_eqdec) σ v0)); try reflexivity.
      simpl.
      unfold imp_ejson_model_to_list.
      case i; simpl; try reflexivity; intros l; clear i.
      rewrite number_iterations.
      revert σ.
      induction l; [ simpl; reflexivity | ].
      intros.
      simpl.
      unfold olift.
      ...
     *)

  End CorrectnessForRewrite.

  (* Concatenation of two object literals:
       recConcat({a: x}, {b: y})  becomes  {a: x, b: y} *)
  Section RecConcatFuse.

    (* the fields of an object literal *)
    Definition imp_ejson_object_fields
               (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op)
      : option (list (string * imp_ejson_expr)) :=
      match e with
      | ImpExprOp (EJsonOpObject atts) el => zip atts el
      | _ => None
      end.

    (* keys for which [ejson_is_record] can answer [None] are refused *)
    Definition imp_ejson_plain_key (s:string) : bool :=
      if string_dec s "$left" then false
      else if string_dec s "$right" then false
      else if string_dec s "$class" then false
      else true.

    Definition imp_ejson_rec_concat_fuse
               (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op)
      : imp_ejson_expr :=
      match e with
      | ImpExprRuntimeCall EJsonRuntimeRecConcat (e1 :: e2 :: nil) =>
        match imp_ejson_object_fields e1, imp_ejson_object_fields e2 with
        | Some r1, Some r2 =>
          if NoDup_dec (domain (r1 ++ r2))
          then
            if forallb imp_ejson_plain_key (domain (r1 ++ r2))
            then
              let r := rec_sort (r1 ++ r2) in
              ImpExprOp (EJsonOpObject (map fst r)) (map snd r)
            else e
          else e
        | _, _ => e
        end
      | _ => e
      end.

    (* applies an expression rewrite to every node of an expression, bottom up *)
    Fixpoint imp_ejson_expr_map_deep
             (f:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op -> imp_ejson_expr)
             (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op)
      : imp_ejson_expr :=
      match e with
      | ImpExprOp op el => f (ImpExprOp op (map (imp_ejson_expr_map_deep f) el))
      | ImpExprRuntimeCall rt el => f (ImpExprRuntimeCall rt (map (imp_ejson_expr_map_deep f) el))
      | _ => f e
      end.

    (* on the expressions that a statement holds directly; the engine does the statements inside *)
    Definition imp_ejson_stmt_expr_rewrite
               (f:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op -> imp_ejson_expr)
               (s:@imp_ejson_stmt foreign_ejson_model foreign_ejson_runtime_op)
      : imp_ejson_stmt :=
      match s with
      | ImpStmtBlock lv ls => ImpStmtBlock (map (fun vd => (fst vd, lift f (snd vd))) lv) ls
      | ImpStmtAssign v e => ImpStmtAssign v (f e)
      | ImpStmtFor v e s1 => ImpStmtFor v (f e) s1
      | ImpStmtForRange v e1 e2 s1 => ImpStmtForRange v (f e1) (f e2) s1
      | ImpStmtIf e s1 s2 => ImpStmtIf (f e) s1 s2
      end.

  End RecConcatFuse.

  Section CorrectnessRecConcatFuse.

    (* values of the fields of an object literal; fails when one of them fails *)
    Local Definition imp_ejson_fields_eval h (σ:pd_jbindings)
          (r:list (string * @imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op))
      : option (list (string * ejson)) :=
      lift_map (fun xe => lift (fun d => (fst xe, d)) (imp_ejson_expr_eval h σ (snd xe))) r.

    Local Lemma imp_ejson_object_eval h σ atts el r :
      zip atts el = Some r ->
      imp_ejson_expr_eval h σ (ImpExprOp (EJsonOpObject atts) el) =
      lift ejobject (imp_ejson_fields_eval h σ r).
    Proof.
      unfold imp_ejson_expr_eval, imp_ejson_fields_eval; simpl.
      revert el r.
      induction atts as [|a atts IH]; intros [|e el] r Hz; simpl in Hz; try discriminate.
      - invcs Hz; reflexivity.
      - destruct (zip atts el) as [r'|] eqn:Hr'; try discriminate.
        invcs Hz; simpl.
        specialize (IH el r' Hr').
        unfold imp_ejson_expr_eval in *.
        match goal with
        | |- context [@ImpEval.imp_expr_eval ?a ?b ?c ?d ?n ?r ?o σ e] =>
          destruct (@ImpEval.imp_expr_eval a b c d n r o σ e)
        end; simpl; [|reflexivity].
        match type of IH with
        | context [lift_map ?g (map ?k el)] => destruct (lift_map g (map k el)) as [dl|]
        end;
          simpl in *;
          match goal with
          | |- context [lift_map ?f r'] => destruct (lift_map f r')
          end; unfold imp_ejson_op_eval in *; simpl in *; try discriminate; try reflexivity.
        all: unfold imp_ejson_model in *; destruct (zip atts dl); simpl in *; congruence.
    Qed.

    Local Lemma imp_ejson_object_fields_eval h σ e r :
      imp_ejson_object_fields e = Some r ->
      imp_ejson_expr_eval h σ e = lift ejobject (imp_ejson_fields_eval h σ r).
    Proof.
      destruct e; try discriminate; simpl.
      destruct i; try discriminate.
      apply imp_ejson_object_eval.
    Qed.

    Local Lemma imp_ejson_fields_eval_app h σ r1 r2 :
      imp_ejson_fields_eval h σ (r1 ++ r2) =
      match imp_ejson_fields_eval h σ r1, imp_ejson_fields_eval h σ r2 with
      | Some v1, Some v2 => Some (v1 ++ v2)
      | _, _ => None
      end.
    Proof.
      unfold imp_ejson_fields_eval.
      induction r1 as [|x r1 IH]; simpl.
      - match goal with
        | |- context [lift_map ?f r2] => destruct (lift_map f r2)
        end; reflexivity.
      - destruct (imp_ejson_expr_eval h σ (snd x)); simpl; [|reflexivity].
        rewrite IH.
        repeat match goal with
               | |- context [lift_map ?f ?l] => destruct (lift_map f l)
               end; reflexivity.
    Qed.

    Local Lemma imp_ejson_fields_eval_domain h σ r v :
      imp_ejson_fields_eval h σ r = Some v -> domain v = domain r.
    Proof.
      unfold imp_ejson_fields_eval.
      revert v.
      induction r as [|x r IH]; simpl; intros v Hv.
      - invcs Hv; reflexivity.
      - destruct (imp_ejson_expr_eval h σ (snd x)); simpl in Hv; try discriminate.
        match type of Hv with
        | context [lift_map ?f r] => destruct (lift_map f r) as [v'|]
        end; simpl in Hv; try discriminate.
        invcs Hv; simpl.
        rewrite (IH v' eq_refl); reflexivity.
    Qed.

    Local Lemma imp_ejson_lift_map_permutation {A B} (f:A -> option B) l l' v :
      Permutation l l' ->
      lift_map f l = Some v ->
      exists v', lift_map f l' = Some v' /\ Permutation v v'.
    Proof.
      intros P; revert v.
      induction P; simpl; intros v Hv.
      - exists v; split; [assumption|reflexivity].
      - destruct (f x); try discriminate.
        destruct (lift_map f l) as [w|]; simpl in Hv; try discriminate.
        invcs Hv.
        destruct (IHP w eq_refl) as [w' [E Pw]].
        rewrite E; simpl.
        eexists; split; [reflexivity|]; auto.
      - destruct (f y); try discriminate.
        destruct (f x); try discriminate.
        destruct (lift_map f l) as [w|]; simpl in *; try discriminate.
        invcs Hv.
        eexists; split; [reflexivity|]; apply perm_swap.
      - destruct (IHP1 v Hv) as [v' [E' P']].
        destruct (IHP2 v' E') as [v'' [E'' P'']].
        exists v''; split; [assumption|].
        etransitivity; eassumption.
    Qed.

    (* sorting the fields of a literal sorts the fields of its value *)
    Local Lemma imp_ejson_fields_eval_sort h σ r :
      NoDup (domain r) ->
      imp_ejson_fields_eval h σ (rec_sort r) =
      lift rec_sort (imp_ejson_fields_eval h σ r).
    Proof.
      intros ND.
      assert (P:Permutation r (rec_sort r)) by (apply rec_sort_perm; assumption).
      destruct (imp_ejson_fields_eval h σ r) as [v|] eqn:Hv; simpl.
      - destruct (imp_ejson_lift_map_permutation _ _ _ _ P Hv) as [v' [Hv' Pv]].
        change (imp_ejson_fields_eval h σ (rec_sort r) = Some v') in Hv'.
        rewrite Hv'; f_equal.
        rewrite (drec_sort_perm_eq v v').
        + symmetry; apply rec_sorted_id.
          rewrite (imp_ejson_fields_eval_domain _ _ _ _ Hv').
          eapply (rec_sort_sorted r); reflexivity.
        + rewrite (imp_ejson_fields_eval_domain _ _ _ _ Hv); assumption.
        + assumption.
      - destruct (imp_ejson_fields_eval h σ (rec_sort r)) as [v'|] eqn:Hv'; [|reflexivity].
        destruct (imp_ejson_lift_map_permutation _ _ _ _ (Permutation_sym P) Hv') as [v [Hv2 _]].
        change (imp_ejson_fields_eval h σ r = Some v) in Hv2.
        congruence.
    Qed.

    Local Lemma imp_ejson_plain_keys_is_record (v:list (string * @ejson foreign_ejson_model)) :
      forallb imp_ejson_plain_key (domain v) = true ->
      ejson_is_record (ejobject v) = Some v.
    Proof.
      unfold imp_ejson_plain_key.
      destruct v as [|[s1 j1] [|[s2 j2] [|]]]; simpl; intros H;
        try reflexivity.
      - destruct (string_dec s1 "$left"); try discriminate.
        destruct (string_dec s1 "$right"); try discriminate.
        destruct j1; reflexivity.
      - destruct j1; try reflexivity.
        destruct (string_dec s1 "$class"); [|reflexivity].
        destruct (string_dec s1 "$left"); try discriminate.
        destruct (string_dec s1 "$right"); discriminate.
      - destruct j1; reflexivity.
    Qed.

    Lemma imp_ejson_rec_concat_fuse_correct h (σ:pd_jbindings)
          (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op) :
      imp_ejson_expr_eval h σ e = imp_ejson_expr_eval h σ (imp_ejson_rec_concat_fuse e).
    Proof.
      destruct e as [| | | |rt el]; try reflexivity.
      destruct rt; try reflexivity.
      destruct el as [|e1 [|e2 [|]]]; try reflexivity.
      unfold imp_ejson_rec_concat_fuse.
      destruct (imp_ejson_object_fields e1) as [r1|] eqn:H1; [|reflexivity].
      destruct (imp_ejson_object_fields e2) as [r2|] eqn:H2; [|reflexivity].
      destruct (NoDup_dec (domain (r1 ++ r2))) as [ND|]; [|reflexivity].
      destruct (forallb imp_ejson_plain_key (domain (r1 ++ r2))) eqn:Hplain; [|reflexivity].
      cbv zeta.
      rewrite (imp_ejson_object_eval h σ (map fst (rec_sort (r1 ++ r2)))
                 (map snd (rec_sort (r1 ++ r2))) (rec_sort (r1 ++ r2))).
      2: { generalize (rec_sort (r1 ++ r2)); intros l.
           induction l as [|[a b] l IH]; simpl; [|rewrite IH]; reflexivity. }
      rewrite imp_ejson_fields_eval_sort by assumption.
      rewrite imp_ejson_fields_eval_app.
      apply (imp_ejson_object_fields_eval h σ) in H1.
      apply (imp_ejson_object_fields_eval h σ) in H2.
      unfold imp_ejson_expr_eval in *; simpl.
      rewrite H1, H2.
      unfold domain in Hplain; rewrite map_app, forallb_app in Hplain.
      destruct Hplain as [P1 P2].
      destruct (imp_ejson_fields_eval h σ r1) as [v1|] eqn:Hv1;
        destruct (imp_ejson_fields_eval h σ r2) as [v2|] eqn:Hv2;
          cbn [lift lift_map olift]; try reflexivity.
      unfold imp_ejson_runtime_eval, ejson_runtime_eval, apply_binary.
      rewrite (imp_ejson_plain_keys_is_record v1), (imp_ejson_plain_keys_is_record v2).
      - reflexivity.
      - rewrite (imp_ejson_fields_eval_domain _ _ _ _ Hv2); exact P2.
      - rewrite (imp_ejson_fields_eval_domain _ _ _ _ Hv1); exact P1.
    Qed.

    Lemma imp_ejson_expr_map_deep_correct h
          (f:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op -> imp_ejson_expr) :
      (forall σ e, imp_ejson_expr_eval h σ e = imp_ejson_expr_eval h σ (f e)) ->
      forall σ e,
        imp_ejson_expr_eval h σ e = imp_ejson_expr_eval h σ (imp_ejson_expr_map_deep f e).
    Proof.
      intros Hf σ e.
      induction e as [| | |op el IH|rt el IH] using Imp.imp_expr_ind;
        cbn [imp_ejson_expr_map_deep]; rewrite <- Hf; try reflexivity;
          unfold imp_ejson_expr_eval; simpl; f_equal; f_equal;
            rewrite map_map; apply map_ext_in;
              exact (proj1 (Forall_forall _ _) IH).
    Qed.

    Lemma imp_ejson_stmt_expr_rewrite_correct h
          (f:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op -> imp_ejson_expr) :
      (forall σ e, imp_ejson_expr_eval h σ e = imp_ejson_expr_eval h σ (f e)) ->
      forall s σ,
        imp_ejson_stmt_eval h s σ = imp_ejson_stmt_eval h (imp_ejson_stmt_expr_rewrite f s) σ.
    Proof.
      intros Hf s σ.
      unfold imp_ejson_expr_eval in Hf.
      unfold imp_ejson_stmt_eval.
      destruct s; simpl.
      - rewrite ImpEval.imp_decls_erase_remove_map.
        match goal with
        | |- ImpEval.imp_decls_erase (olift ?k ?a) _ = ImpEval.imp_decls_erase (olift ?k ?b) _ =>
          assert (E:a = b); [|rewrite E; reflexivity]
        end.
        unfold ImpEval.imp_decls_eval.
        match goal with
        | |- fold_left ?F _ ?a = fold_left ?F _ ?b => change b with a; generalize a
        end.
        induction l as [|[x [e|]] l IHl]; intros o; simpl; [reflexivity| |apply IHl].
        rewrite IHl.
        destruct o as [σ'|]; [|reflexivity].
        rewrite <- Hf; reflexivity.
      - rewrite <- Hf; reflexivity.
      - rewrite <- Hf; reflexivity.
      - rewrite <- !Hf; reflexivity.
      - rewrite <- Hf; reflexivity.
    Qed.

  End CorrectnessRecConcatFuse.

  Section ExamplesRecConcatFuse.

    Local Open Scope string_scope.

    Local Notation cat a b := (ImpExprRuntimeCall EJsonRuntimeRecConcat [a; b]).
    Local Notation obj atts el := (ImpExprOp (EJsonOpObject atts) el).
    Local Notation x := (ImpExprVar "x").
    Local Notation y := (ImpExprVar "y").
    Local Notation z := (ImpExprVar "z").

    Local Notation fuse e :=
      (imp_ejson_expr_map_deep imp_ejson_rec_concat_fuse
         (e : @imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op)).

    (* three fields given out of order become one literal, sorted by key *)
    Example imp_ejson_rec_concat_fuse_sorts :
      fuse (cat (obj ["b"] [x]) (cat (obj ["c"] [y]) (obj ["a"] [z])))
      = obj ["a"; "b"; "c"] [z; x; y].
    Proof. reflexivity. Qed.

    (* a duplicate key: unchanged *)
    Example imp_ejson_rec_concat_fuse_duplicate :
      fuse (cat (obj ["a"] [x]) (obj ["a"] [y])) = cat (obj ["a"] [x]) (obj ["a"] [y]).
    Proof. reflexivity. Qed.

    (* a key that can make a value something else than a record: unchanged *)
    Example imp_ejson_rec_concat_fuse_left :
      fuse (cat (obj ["$left"] [x]) (obj ["a"] [y])) = cat (obj ["$left"] [x]) (obj ["a"] [y]).
    Proof. reflexivity. Qed.

    (* one side is not a literal: unchanged *)
    Example imp_ejson_rec_concat_fuse_variable :
      fuse (cat (obj ["a"] [x]) y) = cat (obj ["a"] [x]) y.
    Proof. reflexivity. Qed.

    (* attributes and expressions of different lengths: unchanged *)
    Example imp_ejson_rec_concat_fuse_lengths :
      fuse (cat (obj ["a"; "b"] [x]) (obj ["c"] [y])) = cat (obj ["a"; "b"] [x]) (obj ["c"] [y]).
    Proof. reflexivity. Qed.

  End ExamplesRecConcatFuse.

  (* Union with a one-element array:
       union(a, array(x))  becomes  arrayPush(a, x) *)
  Section ArrayUnionPush.

    (* union(a, array(x)) is a push of x onto a *)
    Definition imp_ejson_union_push
               (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op)
      : imp_ejson_expr :=
      match e with
      | ImpExprRuntimeCall EJsonRuntimeUnion
          (a :: ImpExprRuntimeCall EJsonRuntimeArray (x :: nil) :: nil) =>
        ImpExprRuntimeCall EJsonRuntimeArrayPush (a :: x :: nil)
      | _ => e
      end.

  End ArrayUnionPush.

  Section CorrectnessArrayUnionPush.

    Lemma imp_ejson_union_push_correct h (σ:pd_jbindings)
          (e:@imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op) :
      imp_ejson_expr_eval h σ e = imp_ejson_expr_eval h σ (imp_ejson_union_push e).
    Proof.
      destruct e as [| | | |rt el]; try reflexivity;
        destruct rt; try reflexivity;
          destruct el as [|a [|b l]]; try reflexivity;
            destruct b as [| | | |rt' el']; try reflexivity;
              destruct rt'; try reflexivity;
                destruct el' as [|x [|]]; try reflexivity;
                  destruct l; try reflexivity.
      unfold imp_ejson_union_push, imp_ejson_expr_eval; simpl.
      repeat match goal with
             | |- context [@ImpEval.imp_expr_eval ?a ?b ?c ?d ?n ?r ?o σ ?e] =>
               destruct (@ImpEval.imp_expr_eval a b c d n r o σ e); simpl
             end; reflexivity.
    Qed.

  End CorrectnessArrayUnionPush.

  Section ExamplesArrayUnionPush.

    Local Open Scope string_scope.

    Local Notation union a b := (ImpExprRuntimeCall EJsonRuntimeUnion [a; b]).
    Local Notation array el := (ImpExprRuntimeCall EJsonRuntimeArray el).
    Local Notation v := (ImpExprVar "v").
    Local Notation w := (ImpExprVar "w").
    Local Notation x := (ImpExprVar "x").
    Local Notation y := (ImpExprVar "y").

    Local Notation push e :=
      (imp_ejson_union_push
         (e : @imp_ejson_expr foreign_ejson_model foreign_ejson_runtime_op)).

    Example imp_ejson_union_push_singleton :
      push (union v (array [x])) = ImpExprRuntimeCall EJsonRuntimeArrayPush [v; x].
    Proof. reflexivity. Qed.

    (* an array of two elements: unchanged *)
    Example imp_ejson_union_push_two :
      push (union v (array [x; y])) = union v (array [x; y]).
    Proof. reflexivity. Qed.

    (* the right side is not an array literal: unchanged *)
    Example imp_ejson_union_push_variable :
      push (union v w) = union v w.
    Proof. reflexivity. Qed.

    (* the one-element array on the left: unchanged *)
    Example imp_ejson_union_push_left :
      push (union (array [x]) v) = union (array [x]) v.
    Proof. reflexivity. Qed.

  End ExamplesArrayUnionPush.

End ImpEJsonRewrite.
