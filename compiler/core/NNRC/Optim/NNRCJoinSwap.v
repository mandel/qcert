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

(** The two loops of a join are swapped when its result is only summed or
    counted, so that the loop starts from the filtered table:

    flatten { either x.k1 (h => flatten { e | y in F(lookup[k2](b, left h)) })
                          (r => {}) | x in $a }
    ~>
    flatten { either y.k2 (h => flatten { e | x in lookup[k1]($a, left h) })
                          (r => {}) | y in F(b) }

    where [F] is a sequence of lookups of constants. The rows are the same, in
    another order: the rewrite applies under a grouping without key whose body
    reads the group only as a bag, under a sum of naturals or a count. *)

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
Require Import Permutation.
Require Import Lia.
Require Import TNNRCEq.
Require Import OptimizerStep.

Section NNRCJoinSwap.

  (** ** The rewrite *)
  Section rewrite.
    Context {fruntime:foreign_runtime}.

    (** constant lookups put around a collection, innermost first *)
    Definition lookup_wrap (b:nnrc) (ls:list (string * nnrc)) : nnrc :=
      fold_left (fun s kv => NNRCBinop (OpBagLookup (fst kv)) s (snd kv)) ls b.

    (** [s] is constant lookups around the lookup of [Left(h)] by [k2] in [b] *)
    Fixpoint join_chain (h:var) (s:nnrc)
      : option (nnrc * string * list (string * nnrc)) :=
      match s with
      | NNRCBinop (OpBagLookup k) s1 v =>
        if nnrc_eqdec v (NNRCUnop OpLeft (NNRCVar h))
        then (* the keyed lookup must be the innermost one *)
          match s1 with
          | NNRCBinop (OpBagLookup _) _ _ => None
          | _ => Some (s1, k, nil)
          end
        else
          match v with
          | NNRCConst _ | NNRCUnop OpLeft (NNRCConst _) =>
            match join_chain h s1 with
            | Some (b, k2, ls) => Some (b, k2, ls ++ (k, v) :: nil)
            | None => None
            end
          | _ => None
          end
      | _ => None
      end.

    Definition join_swap (j:nnrc) : option nnrc :=
      match j with
      | NNRCUnop
          OpFlatten
          (NNRCFor
             x (NNRCGetConstant a)
             (NNRCEither
                (NNRCUnop (OpDot k1) (NNRCVar x'))
                h (NNRCUnop OpFlatten (NNRCFor y wb e))
                r (NNRCConst (dcoll nil)))) =>
        match join_chain h wb with
        | Some (b, k2, ls) =>
          if String.eqb x' x
             && match ls with nil => false | _ => true end
             && negb (String.eqb x h) && negb (String.eqb x y)
             && negb (String.eqb h y)
             && negb (existsb (String.eqb x) (nnrc_free_vars b))
             && negb (existsb (String.eqb h) (nnrc_free_vars b))
          then
            Some
              (NNRCUnop
                 OpFlatten
                 (NNRCFor
                    y (lookup_wrap b ls)
                    (NNRCEither
                       (NNRCUnop (OpDot k2) (NNRCVar y))
                       h (NNRCUnop
                            OpFlatten
                            (NNRCFor
                               x (NNRCBinop (OpBagLookup k1)
                                            (NNRCGetConstant a)
                                            (NNRCUnop OpLeft (NNRCVar h)))
                               e))
                       r (NNRCConst (dcoll nil)))))
          else None
        | None => None
        end
      | _ => None
      end.

    (** [e] is the bag [t.g] *)
    Definition is_group (t:var) (g:string) (e:nnrc) : bool :=
      match e with
      | NNRCUnop (OpDot g') (NNRCVar x) => String.eqb g' g && String.eqb x t
      | _ => false
      end.

    (** the body [f] of a loop on [r] does not read [t] *)
    Definition loop_ignores (t r:var) (f:nnrc) : bool :=
      String.eqb r t || negb (existsb (String.eqb t) (nnrc_free_vars f)).

    (** [u(e)] is an aggregate of the bag [t.g] that ignores its order *)
    Definition group_agg (t:var) (g:string) (u:unary_op) (e:nnrc) : bool :=
      match u with
      | OpCount => is_group t g e
      | OpNatSum =>
        match e with
        | NNRCUnop OpFlatten (NNRCFor r s f) => is_group t g s && loop_ignores t r f
        | NNRCFor r s f => is_group t g s && loop_ignores t r f
        | _ => false
        end
      | _ => false
      end.

    (** [e] reads [t] only as the bag [t.g] under a sum of naturals or a
        count *)
    Fixpoint perm_use (t:var) (g:string) (e:nnrc) : bool :=
      match e with
      | NNRCGetConstant _ => true
      | NNRCVar x => negb (String.eqb x t)
      | NNRCConst _ => true
      | NNRCBinop _ e1 e2 => perm_use t g e1 && perm_use t g e2
      | NNRCUnop u e1 => group_agg t g u e1 || perm_use t g e1
      | NNRCLet x e1 e2 =>
        perm_use t g e1 && (String.eqb x t || perm_use t g e2)
      | NNRCFor x e1 e2 =>
        perm_use t g e1 && (String.eqb x t || perm_use t g e2)
      | NNRCIf e1 e2 e3 =>
        perm_use t g e1 && perm_use t g e2 && perm_use t g e3
      | NNRCEither ed xl el xr er =>
        perm_use t g ed
        && (String.eqb xl t || perm_use t g el)
        && (String.eqb xr t || perm_use t g er)
      | NNRCGroupBy _ _ e1 => perm_use t g e1
      end.

    Definition tgroup_join_swap_fun (e:nnrc) : nnrc :=
      match e with
      | NNRCFor t (NNRCGroupBy g nil j) body =>
        match join_swap j with
        | Some j' =>
          if perm_use t g body then NNRCFor t (NNRCGroupBy g nil j') body else e
        | None => e
        end
      | _ => e
      end.

  End rewrite.

  (** ** Semantic facts *)
  Ltac join_swap_if e :=
    match goal with
    | |- context [if ?q then _ else _] => destruct q as [e|e]
    end.

  Section semantics.
    Context {fruntime:foreign_runtime}.
    Context {h:brand_relation_t}.

    Lemma join_swap_equiv_bind {B} fv x (b:B) l1 l2 :
      lookup_equiv_on (remove string_eqdec x fv) l1 l2 ->
      lookup_equiv_on fv ((x,b)::l1) ((x,b)::l2).
    Proof.
      intros eqq v inn; simpl.
      destruct (string_eqdec v x) as [e|neq]; trivial.
      apply eqq.
      apply in_in_remove; trivial.
    Qed.

    Lemma join_swap_group_by_eval cenv env g sl e :
      nnrc_core_eval h cenv env (nnrc_group_by g sl e)
      = match nnrc_core_eval h cenv env e with
        | Some (dcoll l) => lift dcoll (group_by_nested_eval_table g sl l)
        | _ => None
        end.
    Proof.
      destruct (nnrc_core_eval h cenv env e) as [d| ] eqn:eqe.
      - destruct d;
          try (unfold nnrc_group_by; cbn [nnrc_core_eval]; rewrite eqe;
               reflexivity).
        apply nnrc_group_by_correct; exact eqe.
      - apply nnrc_group_by_correct_none; exact eqe.
    Qed.

    Lemma join_swap_rproject_nil (r:list (string*data)) :
      rproject r nil = nil.
    Proof.
      unfold rproject.
      induction r as [|a r IHr]; simpl; trivial.
    Qed.

    Lemma join_swap_bdistinct_const (k:data) l :
      (forall d, In d l -> d = k) ->
      l <> nil ->
      bdistinct l = k :: nil.
    Proof.
      induction l as [|a l IHl]; intros same ne; [congruence| ].
      assert (a = k) by (apply same; simpl; auto); subst a.
      destruct l as [|b l]; [reflexivity| ].
      cbn [bdistinct] in *.
      rewrite IHl; [ |intros; apply same; simpl; auto|discriminate].
      simpl. destruct (equiv_dec k k) as [_|neq]; [reflexivity| ].
      elim neq; reflexivity.
    Qed.

    (** A grouping without key makes at most one group: the whole bag *)
    Lemma join_swap_group_nil g l :
      (forall d, In d l -> exists r, d = drec r) ->
      group_by_nested_eval_table g nil l
      = Some (match l with
              | nil => nil
              | _ => drec ((g, dcoll l) :: nil) :: nil
              end).
    Proof.
      intros rows.
      set (kf := fun d : data =>
                   match d with
                   | drec r => Some (drec (rproject r nil))
                   | _ => None
                   end).
      assert (kfeq:forall d, In d l -> kf d = Some (drec nil)).
      { intros d inn. destruct (rows d inn) as [r ?]; subst d; simpl.
        rewrite join_swap_rproject_nil; reflexivity. }
      assert (keys:lift_map kf l = Some (map (fun _ => drec nil) l)).
      { clear rows. induction l as [|a l IHl]; [reflexivity| ].
        cbn [lift_map map]. rewrite (kfeq a) by (simpl; auto).
        rewrite IHl; [reflexivity| ].
        intros d inn; apply kfeq; simpl; auto. }
      assert (group:group_of_key kf (drec nil) l = Some l).
      { unfold group_of_key. clear rows keys.
        induction l as [|a l IHl]; [reflexivity| ].
        cbn [lift_filter]. unfold key_is_eq_r at 1.
        rewrite (kfeq a) by (simpl; auto). cbn [olift2].
        destruct (data_eq_dec (drec nil) (drec nil)) as [_|neq]; [ |congruence].
        rewrite IHl; [reflexivity| ].
        intros d inn; apply kfeq; simpl; auto. }
      unfold group_by_nested_eval_table, group_by_nested_eval_keys_partition,
      group_by_nested_eval, to_partitions.
      fold kf. rewrite keys. cbn [lift olift].
      destruct l as [|a l]; [reflexivity| ].
      rewrite (join_swap_bdistinct_const (drec nil));
        [ |intros d inn; apply in_map_iff in inn;
           destruct inn as [? [? _]]; congruence|discriminate].
      cbn [lift_map]. rewrite group. cbn [olift lift].
      reflexivity.
    Qed.

    (** *** The order of a bag does not matter to a count or a sum *)

    Lemma join_swap_lift_map_perm {A B} (f:A -> option B) l l' :
      Permutation l l' ->
      match lift_map f l, lift_map f l' with
      | Some r, Some r' => Permutation r r'
      | None, None => True
      | _, _ => False
      end.
    Proof.
      induction 1; cbn [lift_map].
      - constructor.
      - destruct (f x); trivial.
        destruct (lift_map f l), (lift_map f l'); simpl; trivial.
        constructor; trivial.
      - destruct (f x), (f y), (lift_map f l); simpl; trivial.
        constructor.
      - destruct (lift_map f l), (lift_map f l'), (lift_map f l'');
          try contradiction; trivial.
        etransitivity; eauto.
    Qed.

    Lemma join_swap_oflatten_perm l l' :
      Permutation l l' ->
      match oflatten l, oflatten l' with
      | Some r, Some r' => Permutation r r'
      | None, None => True
      | _, _ => False
      end.
    Proof.
      unfold oflatten.
      induction 1; cbn [lift_flat_map].
      - constructor.
      - destruct x; trivial.
        destruct (lift_flat_map _ l), (lift_flat_map _ l'); simpl; trivial.
        apply Permutation_app_head; trivial.
      - destruct x, y; simpl; trivial;
          match goal with
          | |- context [lift_flat_map ?f ?li] => destruct (lift_flat_map f li)
          end; simpl; trivial.
        rewrite !app_assoc.
        apply Permutation_app_tail, Permutation_app_comm.
      - destruct (lift_flat_map _ l), (lift_flat_map _ l'), (lift_flat_map _ l'');
          try contradiction; trivial.
        etransitivity; eauto.
    Qed.

    Lemma join_swap_dsum_perm l l' :
      Permutation l l' -> dsum l = dsum l'.
    Proof.
      induction 1; cbn [dsum].
      - reflexivity.
      - destruct x; trivial. rewrite IHPermutation; reflexivity.
      - destruct x, y; trivial.
        destruct (dsum l); simpl; trivial.
        f_equal; lia.
      - congruence.
    Qed.

    (** The environments differ only in the order of the group bound to [t] *)
    Definition join_swap_rel (t:var) (g:string) (l l':list data)
               (env env':bindings) : Prop :=
      (forall v, v <> t -> lookup equiv_dec env v = lookup equiv_dec env' v)
      /\ lookup equiv_dec env t = Some (drec ((g, dcoll l) :: nil))
      /\ lookup equiv_dec env' t = Some (drec ((g, dcoll l') :: nil)).

    Lemma join_swap_rel_bind t g l l' env env' x d :
      join_swap_rel t g l l' env env' ->
      x <> t ->
      join_swap_rel t g l l' ((x,d)::env) ((x,d)::env').
    Proof.
      intros [same [r r']] ne; split; [ |split].
      - intros v nv; simpl.
        join_swap_if e; [reflexivity|apply same; exact nv].
      - simpl. join_swap_if e; [elim ne; symmetry; exact e|exact r].
      - simpl. join_swap_if e; [elim ne; symmetry; exact e|exact r'].
    Qed.

    Lemma join_swap_rel_shadow t g l l' env env' d :
      join_swap_rel t g l l' env env' ->
      lookup_equiv ((t,d)::env) ((t,d)::env').
    Proof.
      intros [same _] v; simpl.
      join_swap_if e; [reflexivity|apply same; exact e].
    Qed.

    (** a loop body that ignores [t] *)
    Lemma join_swap_loop_ignores t g l l' env env' r f d cenv :
      join_swap_rel t g l l' env env' ->
      loop_ignores t r f = true ->
      nnrc_core_eval h cenv ((r,d)::env) (nnrc_to_nnrc_base f)
      = nnrc_core_eval h cenv ((r,d)::env') (nnrc_to_nnrc_base f).
    Proof.
      intros rel ig.
      unfold loop_ignores in ig. apply orb_true_iff in ig.
      destruct ig as [e|nin].
      - apply String.eqb_eq in e; subst r.
        apply nnrc_core_eval_lookup_equiv_prop; trivial.
        eapply join_swap_rel_shadow; eauto.
      - apply nnrc_core_eval_lookup_equiv_on.
        rewrite <- nnrc_to_nnrc_base_free_vars_same.
        intros v inn; simpl.
        join_swap_if ee; [reflexivity| ].
        destruct rel as [same _]. apply same.
          intros ?; subst v.
          apply negb_true_iff in nin.
          assert (existsb (String.eqb t) (nnrc_free_vars f) = true)
            by (apply existsb_exists; exists t; split;
                [exact inn|apply String.eqb_refl]).
          congruence.
    Qed.

    Lemma join_swap_is_group t g l l' env env' s cenv :
      join_swap_rel t g l l' env env' ->
      is_group t g s = true ->
      nnrc_core_eval h cenv env (nnrc_to_nnrc_base s) = Some (dcoll l)
      /\ nnrc_core_eval h cenv env' (nnrc_to_nnrc_base s) = Some (dcoll l').
    Proof.
      intros [_ [r r']] isg.
      destruct s as [ | | | |u s1| | | | | ]; try discriminate isg.
      destruct u; try discriminate isg.
      destruct s1; try discriminate isg.
      simpl in isg. apply andb_true_iff in isg. destruct isg as [eg et].
      apply String.eqb_eq in eg; apply String.eqb_eq in et; subst.
      cbn [nnrc_to_nnrc_base nnrc_core_eval].
      rewrite r, r'. cbn [olift unary_op_eval].
      unfold edot; simpl.
      destruct (string_eqdec g g) as [_|neq]; [ |elim neq; reflexivity].
      split; reflexivity.
    Qed.

    Lemma join_swap_group_agg t g l l' env env' u e cenv :
      Permutation l l' ->
      join_swap_rel t g l l' env env' ->
      group_agg t g u e = true ->
      nnrc_core_eval h cenv env (nnrc_to_nnrc_base (NNRCUnop u e))
      = nnrc_core_eval h cenv env' (nnrc_to_nnrc_base (NNRCUnop u e)).
    Proof.
      intros perm rel agg.
      cbn [nnrc_to_nnrc_base nnrc_core_eval].
      destruct u; try discriminate agg; simpl in agg.
      - destruct (join_swap_is_group t g l l' env env' e cenv rel agg)
          as [ev ev'].
        rewrite ev, ev'. cbn [olift unary_op_eval ondcoll lift].
        unfold bcount. rewrite (Permutation_length perm). reflexivity.
      - assert (loop:forall r s f,
                   is_group t g s && loop_ignores t r f = true ->
                   match
                     nnrc_core_eval h cenv env
                                    (nnrc_to_nnrc_base (NNRCFor r s f)),
                     nnrc_core_eval h cenv env'
                                    (nnrc_to_nnrc_base (NNRCFor r s f))
                   with
                   | Some (dcoll z), Some (dcoll z') => Permutation z z'
                   | None, None => True
                   | _, _ => False
                   end).
        { intros r s f cond. apply andb_true_iff in cond.
          destruct cond as [isg ig].
          destruct (join_swap_is_group t g l l' env env' s cenv rel isg)
            as [ev ev'].
          cbn [nnrc_to_nnrc_base nnrc_core_eval].
          rewrite ev, ev'.
          rewrite (lift_map_ext
                     (fun d1 => nnrc_core_eval h cenv ((r,d1)::env')
                                               (nnrc_to_nnrc_base f))
                     (fun d1 => nnrc_core_eval h cenv ((r,d1)::env)
                                               (nnrc_to_nnrc_base f)) l')
            by (intros; symmetry; eapply join_swap_loop_ignores; eauto).
          pose proof (join_swap_lift_map_perm
                        (fun d1 => nnrc_core_eval h cenv ((r,d1)::env)
                                                  (nnrc_to_nnrc_base f))
                        _ _ perm) as P.
          destruct (lift_map _ l), (lift_map _ l'); simpl; trivial. }
        destruct e as [ | | | |u e| |r s f| | | ]; try discriminate agg.
        + destruct u; try discriminate agg.
          destruct e as [ | | | | | |r s f| | | ]; try discriminate agg.
          specialize (loop r s f agg).
          set (lp := NNRCFor r s f) in *.
          assert (flat:forall en,
                     nnrc_core_eval h cenv en
                       (nnrc_to_nnrc_base (NNRCUnop OpFlatten lp))
                     = olift (fun d => unary_op_eval h OpFlatten d)
                             (nnrc_core_eval h cenv en (nnrc_to_nnrc_base lp)))
            by reflexivity.
          rewrite !flat.
          destruct (nnrc_core_eval h cenv env (nnrc_to_nnrc_base lp))
            as [d| ];
            destruct (nnrc_core_eval h cenv env' (nnrc_to_nnrc_base lp))
            as [d'| ];
            try contradiction; [ |destruct d; contradiction|reflexivity].
          destruct d; try contradiction.
          destruct d'; try contradiction.
          cbn [olift unary_op_eval lift_oncoll].
          pose proof (join_swap_oflatten_perm _ _ loop) as P.
          match goal with
          | |- context [oflatten ?a] =>
            destruct (oflatten a);
              match goal with
              | |- context [oflatten ?b] => destruct (oflatten b)
              end
          end; try contradiction; cbn [lift olift lift_oncoll]; trivial.
          rewrite (join_swap_dsum_perm _ _ P). reflexivity.
        + specialize (loop r s f agg).
          destruct (nnrc_core_eval h cenv env
                                   (nnrc_to_nnrc_base (NNRCFor r s f)))
            as [d| ];
            destruct (nnrc_core_eval h cenv env'
                                     (nnrc_to_nnrc_base (NNRCFor r s f)))
            as [d'| ];
            try contradiction; [ |destruct d; contradiction|reflexivity].
          destruct d; try contradiction.
          destruct d'; try contradiction.
          cbn [olift unary_op_eval lift_oncoll].
          rewrite (join_swap_dsum_perm _ _ loop). reflexivity.
    Qed.

    Lemma join_swap_perm_use t g l l' cenv e :
      Permutation l l' ->
      perm_use t g e = true ->
      forall env env',
        join_swap_rel t g l l' env env' ->
        nnrc_core_eval h cenv env (nnrc_to_nnrc_base e)
        = nnrc_core_eval h cenv env' (nnrc_to_nnrc_base e).
    Proof.
      intros perm.
      assert (under:forall x f env env' d,
                 join_swap_rel t g l l' env env' ->
                 (String.eqb x t || perm_use t g f) = true ->
                 (perm_use t g f = true ->
                  forall env env',
                    join_swap_rel t g l l' env env' ->
                    nnrc_core_eval h cenv env (nnrc_to_nnrc_base f)
                    = nnrc_core_eval h cenv env' (nnrc_to_nnrc_base f)) ->
                 nnrc_core_eval h cenv ((x,d)::env) (nnrc_to_nnrc_base f)
                 = nnrc_core_eval h cenv ((x,d)::env') (nnrc_to_nnrc_base f)).
      { intros x f env env' d rel use IH.
        destruct (String.eqb x t) eqn:ext.
        - apply String.eqb_eq in ext; subst x.
          apply nnrc_core_eval_lookup_equiv_prop; trivial.
          eapply join_swap_rel_shadow; eauto.
        - apply String.eqb_neq in ext.
          apply IH; trivial.
          apply join_swap_rel_bind; trivial. }
      induction e; intros use env env' rel; cbn [perm_use] in use.
      - reflexivity.
      - cbn [nnrc_to_nnrc_base nnrc_core_eval].
        apply negb_true_iff in use. apply String.eqb_neq in use.
        apply rel; exact use.
      - reflexivity.
      - apply andb_true_iff in use; destruct use as [u1 u2].
        cbn [nnrc_to_nnrc_base nnrc_core_eval].
        rewrite (IHe1 u1 _ _ rel), (IHe2 u2 _ _ rel). reflexivity.
      - apply orb_true_iff in use; destruct use as [agg|use].
        + eapply join_swap_group_agg; eauto.
        + cbn [nnrc_to_nnrc_base nnrc_core_eval].
          rewrite (IHe use _ _ rel). reflexivity.
      - apply andb_true_iff in use; destruct use as [u1 u2].
        cbn [nnrc_to_nnrc_base nnrc_core_eval].
        rewrite (IHe1 u1 _ _ rel).
        destruct (nnrc_core_eval h cenv env' (nnrc_to_nnrc_base e1)); trivial.
        exact (under _ _ _ _ _ rel u2 IHe2).
      - apply andb_true_iff in use; destruct use as [u1 u2].
        cbn [nnrc_to_nnrc_base nnrc_core_eval].
        rewrite (IHe1 u1 _ _ rel).
        destruct (nnrc_core_eval h cenv env' (nnrc_to_nnrc_base e1))
          as [d| ]; trivial.
        destruct d; trivial.
        f_equal. apply lift_map_ext; intros.
        exact (under _ _ _ _ _ rel u2 IHe2).
      - apply andb_true_iff in use; destruct use as [u12 u3].
        apply andb_true_iff in u12; destruct u12 as [u1 u2].
        cbn [nnrc_to_nnrc_base nnrc_core_eval].
        rewrite (IHe1 u1 _ _ rel), (IHe2 u2 _ _ rel), (IHe3 u3 _ _ rel).
        reflexivity.
      - apply andb_true_iff in use; destruct use as [u12 u3].
        apply andb_true_iff in u12; destruct u12 as [u1 u2].
        cbn [nnrc_to_nnrc_base nnrc_core_eval].
        rewrite (IHe1 u1 _ _ rel).
        destruct (nnrc_core_eval h cenv env' (nnrc_to_nnrc_base e1))
          as [d| ]; trivial.
        destruct d; trivial.
        + exact (under _ _ _ _ _ rel u2 IHe2).
        + exact (under _ _ _ _ _ rel u3 IHe3).
      - cbn [nnrc_to_nnrc_base].
        rewrite !join_swap_group_by_eval.
        rewrite (IHe use _ _ rel). reflexivity.
    Qed.

    (** *** Lookups as filters *)

    Definition join_swap_has_field (k:string) (d:data) : Prop :=
      exists r x, d = drec r /\ edot r k = Some x.

    Definition join_swap_key (k:string) (v d:data) : bool :=
      match d with
      | drec r =>
        match edot r k with
        | Some x => if data_eq_dec x v then true else false
        | None => false
        end
      | _ => false
      end.

    Lemma join_swap_bag_lookup k l v :
      (forall d, In d l -> join_swap_has_field k d) ->
      bag_lookup k l v = Some (filter (join_swap_key k v) l).
    Proof.
      unfold bag_lookup.
      induction l as [|a l IHl]; intros fields; [reflexivity| ].
      cbn [lift_filter filter].
      destruct (fields a) as [r [x [? eqx]]]; [simpl; auto| ]; subst a.
      rewrite eqx. cbn [lift join_swap_key]. rewrite eqx.
      rewrite IHl by (intros; apply fields; simpl; auto).
      destruct (data_eq_dec x v); reflexivity.
    Qed.

    Lemma join_swap_lookup_eval cenv env k s v l x :
      nnrc_core_eval h cenv env s = Some (dcoll l) ->
      nnrc_core_eval h cenv env v = Some x ->
      (forall d, In d l -> join_swap_has_field k d) ->
      nnrc_core_eval h cenv env (NNRCBinop (OpBagLookup k) s v)
      = Some (dcoll (filter (join_swap_key k x) l)).
    Proof.
      intros es ev fields.
      cbn [nnrc_core_eval]. rewrite es, ev.
      cbn [olift2 binary_op_eval lift_oncoll].
      rewrite join_swap_bag_lookup by exact fields.
      reflexivity.
    Qed.

    Definition join_swap_constant (v:nnrc) : Prop :=
      (exists d, v = NNRCConst d)
      \/ (exists d, v = NNRCUnop OpLeft (NNRCConst d)).

    Definition join_swap_value (v:nnrc) : data :=
      match v with
      | NNRCConst d => normalize_data h d
      | NNRCUnop OpLeft (NNRCConst d) => dleft (normalize_data h d)
      | _ => dunit
      end.

    Lemma join_swap_value_eval cenv env v :
      join_swap_constant v ->
      nnrc_core_eval h cenv env v = Some (join_swap_value v).
    Proof.
      intros [[d ?]|[d ?]]; subst v; reflexivity.
    Qed.

    Definition join_swap_test (ls:list (string*nnrc)) (d:data) : bool :=
      forallb (fun kv => join_swap_key (fst kv) (join_swap_value (snd kv)) d) ls.

    Lemma join_swap_filter_filter {A} (p q:A -> bool) l :
      filter p (filter q l) = filter (fun a => q a && p a) l.
    Proof.
      induction l as [|a l IHl]; simpl; trivial.
      destruct (q a); simpl; rewrite IHl; trivial.
    Qed.

    Lemma join_swap_wrap_snoc b ls kv :
      lookup_wrap b (ls ++ kv :: nil)
      = NNRCBinop (OpBagLookup (fst kv)) (lookup_wrap b ls) (snd kv).
    Proof.
      unfold lookup_wrap. rewrite fold_left_app. reflexivity.
    Qed.

    Lemma join_swap_constants_snoc ls (kv:string*nnrc) :
      Forall (fun kv => join_swap_constant (snd kv)) (ls ++ kv :: nil) ->
      Forall (fun kv => join_swap_constant (snd kv)) ls
      /\ join_swap_constant (snd kv).
    Proof.
      rewrite !Forall_forall. intros cst. split.
      - intros a inn. apply cst. apply in_or_app; auto.
      - apply cst. apply in_or_app; simpl; auto.
    Qed.

    Lemma join_swap_wrap_eval cenv env b ls l :
      Forall (fun kv => join_swap_constant (snd kv)) ls ->
      (forall kv d, In kv ls -> In d l -> join_swap_has_field (fst kv) d) ->
      nnrc_core_eval h cenv env b = Some (dcoll l) ->
      nnrc_core_eval h cenv env (lookup_wrap b ls)
      = Some (dcoll (filter (join_swap_test ls) l)).
    Proof.
      intros cst fields eb.
      induction ls as [|kv ls IHls] using rev_ind.
      - cbn [lookup_wrap fold_left]. rewrite eb.
        unfold join_swap_test; simpl.
        f_equal; f_equal. clear eb fields.
        induction l as [|a l IHl]; simpl; congruence.
      - apply join_swap_constants_snoc in cst. destruct cst as [cst ck].
        rewrite join_swap_wrap_snoc.
        rewrite (join_swap_lookup_eval
                   cenv env (fst kv) (lookup_wrap b ls) (snd kv)
                   (filter (join_swap_test ls) l) (join_swap_value (snd kv))).
        + rewrite join_swap_filter_filter.
          f_equal; f_equal. apply filter_ext; intros d _.
          unfold join_swap_test. clear.
          induction ls as [|a ls IH]; simpl;
            [rewrite andb_true_r; reflexivity| ].
          rewrite <- andb_assoc, IH; reflexivity.
        + apply IHls; trivial.
          intros kv' d inkv ind. apply fields; trivial.
          apply in_or_app; auto.
        + apply join_swap_value_eval; exact ck.
        + intros d ind. apply filter_In in ind.
          apply fields; [apply in_or_app; simpl; auto|apply ind].
    Qed.

    Lemma join_swap_wrap_base b ls :
      Forall (fun kv => join_swap_constant (snd kv)) ls ->
      nnrc_to_nnrc_base (lookup_wrap b ls)
      = lookup_wrap (nnrc_to_nnrc_base b) ls.
    Proof.
      intros cst.
      induction ls as [|kv ls IHls] using rev_ind; [reflexivity| ].
      apply join_swap_constants_snoc in cst. destruct cst as [cst ck].
      rewrite !join_swap_wrap_snoc.
      cbn [nnrc_to_nnrc_base]. rewrite IHls by trivial.
      destruct ck as [[d e]|[d e]]; rewrite e; reflexivity.
    Qed.

    Lemma join_swap_chain h0 s b k2 ls :
      join_chain h0 s = Some (b, k2, ls) ->
      s = lookup_wrap
            (NNRCBinop (OpBagLookup k2) b (NNRCUnop OpLeft (NNRCVar h0))) ls
      /\ Forall (fun kv => join_swap_constant (snd kv)) ls.
    Proof.
      revert b k2 ls.
      induction s; intros b0 k2 ls eqq; try discriminate eqq.
      destruct b; try discriminate eqq.
      cbn [join_chain] in eqq.
      destruct (nnrc_eqdec s2 (NNRCUnop OpLeft (NNRCVar h0))) as [ev|nev].
      - assert (r:Some (s1, s, @nil (string*nnrc)) = Some (b0, k2, ls)).
        { destruct s1; try exact eqq.
          destruct b; try exact eqq; discriminate eqq. }
        injection r as ? ? ?; subst.
        split; [ |constructor].
        unfold equiv in ev. rewrite ev. reflexivity.
      - assert (cst:join_swap_constant s2).
        { destruct s2; try discriminate eqq.
          - left; eauto.
          - destruct u; try discriminate eqq.
            destruct s2; try discriminate eqq.
            right; eauto. }
        assert (rec:match join_chain h0 s1 with
                    | Some (b, k2, ls) => Some (b, k2, ls ++ (s, s2) :: nil)
                    | None => None
                    end = Some (b0, k2, ls)).
        { destruct cst as [[d e]|[d e]]; rewrite e in *; exact eqq. }
        destruct (join_chain h0 s1) as [[[b1 k1] ls1]| ]; [ |discriminate rec].
        injection rec as ? ? ?; subst b1 k1 ls.
        destruct (IHs1 _ _ _ eq_refl) as [es f].
        split.
        + rewrite join_swap_wrap_snoc. cbn [fst snd]. rewrite <- es. reflexivity.
        + rewrite Forall_forall in *. intros kv inn.
          apply in_app_or in inn. destruct inn as [inn|[e|[]]]; [auto| ].
          subst kv; exact cst.
    Qed.

    (** *** Swapping two nested loops *)

    Lemma join_swap_flat_map_app {A B} (f k:A -> list B) l :
      Permutation (flat_map (fun a => f a ++ k a) l)
                  (flat_map f l ++ flat_map k l).
    Proof.
      induction l as [|a l IHl]; simpl; [constructor| ].
      rewrite IHl, <- !app_assoc.
      apply Permutation_app_head.
      rewrite !app_assoc.
      apply Permutation_app_tail, Permutation_app_comm.
    Qed.

    Lemma join_swap_flat_map_swap {A B C} (f:A -> B -> list C) la lb :
      Permutation (flat_map (fun a => flat_map (fun b => f a b) lb) la)
                  (flat_map (fun b => flat_map (fun a => f a b) la) lb).
    Proof.
      induction la as [|a la IHla]; simpl.
      - induction lb; simpl; trivial.
      - rewrite join_swap_flat_map_app.
        apply Permutation_app_head; exact IHla.
    Qed.

    Lemma join_swap_flat_map_filter {A B} (p:A -> bool) (f:A -> list B) l :
      flat_map f (filter p l)
      = flat_map (fun a => if p a then f a else nil) l.
    Proof.
      induction l as [|a l IHl]; simpl; trivial.
      destruct (p a); simpl; rewrite IHl; trivial.
    Qed.

    Lemma join_swap_either cenv env w d key xl el xr er z :
      nnrc_core_eval h cenv ((w,d)::env) (NNRCUnop (OpDot key) (NNRCVar w))
      = Some z ->
      nnrc_core_eval h cenv ((w,d)::env)
        (NNRCEither (NNRCUnop (OpDot key) (NNRCVar w)) xl el xr er)
      = match z with
        | dleft u => nnrc_core_eval h cenv ((xl,u)::(w,d)::env) el
        | dright u => nnrc_core_eval h cenv ((xr,u)::(w,d)::env) er
        | _ => None
        end.
    Proof.
      intros eqq.
      change (match nnrc_core_eval h cenv ((w,d)::env)
                                   (NNRCUnop (OpDot key) (NNRCVar w)) with
              | Some (dleft u) =>
                nnrc_core_eval h cenv ((xl,u)::(w,d)::env) el
              | Some (dright u) =>
                nnrc_core_eval h cenv ((xr,u)::(w,d)::env) er
              | _ => None
              end
              = match z with
                | dleft u => nnrc_core_eval h cenv ((xl,u)::(w,d)::env) el
                | dright u => nnrc_core_eval h cenv ((xr,u)::(w,d)::env) er
                | _ => None
                end).
      rewrite eqq; reflexivity.
    Qed.

    Lemma join_swap_field cenv env w d key rr z :
      d = drec rr ->
      edot rr key = Some z ->
      nnrc_core_eval h cenv ((w,d)::env) (NNRCUnop (OpDot key) (NNRCVar w))
      = Some z.
    Proof.
      intros ? ez; subst d.
      cbn [nnrc_core_eval lookup].
      destruct (equiv_dec w w) as [_|neq]; [ |elim neq; reflexivity].
      exact ez.
    Qed.

    Lemma join_swap_flat_for cenv env x e1 e2 l (f:data -> list data) :
      nnrc_core_eval h cenv env e1 = Some (dcoll l) ->
      (forall d, In d l ->
                 nnrc_core_eval h cenv ((x,d)::env) e2 = Some (dcoll (f d))) ->
      nnrc_core_eval h cenv env (NNRCUnop OpFlatten (NNRCFor x e1 e2))
      = Some (dcoll (flat_map f l)).
    Proof.
      intros ev1 ev2.
      cbn [nnrc_core_eval]. rewrite ev1.
      assert (body:exists ls,
                 lift_map (fun d => nnrc_core_eval h cenv ((x,d)::env) e2) l
                 = Some ls /\ oflatten ls = Some (flat_map f l)).
      { clear ev1. induction l as [|a l IHl]; [exists nil; split; reflexivity| ].
        destruct IHl as [ls [el fl]]; [intros; apply ev2; simpl; auto| ].
        exists (dcoll (f a) :: ls).
        cbn [lift_map flat_map]. rewrite (ev2 a) by (simpl; auto).
        rewrite el. split; [reflexivity| ].
        apply oflatten_cons; exact fl. }
      destruct body as [ls [el fl]].
      transitivity (olift (fun d => unary_op_eval h OpFlatten d)
                          (Some (dcoll ls))).
      - f_equal.
        change (Some (dcoll ls)) with (lift dcoll (Some ls)).
        rewrite <- el. reflexivity.
      - cbn [olift unary_op_eval lift_oncoll]. rewrite fl. reflexivity.
    Qed.

  End semantics.

  (** ** Correctness *)
  Section correctness.
    Context {m:basic_model}.

    Lemma join_swap_type_free_vars τc τ1 τ2 e τ :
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
        apply IHtyp2. apply join_swap_equiv_bind; trivial.
      - econstructor; eauto.
        apply IHtyp2. apply join_swap_equiv_bind; trivial.
      - econstructor; eauto.
      - econstructor; eauto.
        + apply IHtyp2. apply join_swap_equiv_bind; trivial.
        + apply IHtyp3. apply join_swap_equiv_bind; trivial.
    Qed.

    Lemma join_swap_wrap_type τc Γ b ls T :
      Forall (fun kv => join_swap_constant (snd kv)) ls ->
      nnrc_core_type τc Γ (lookup_wrap b ls) T ->
      nnrc_core_type τc Γ b T
      /\ (forall Γ' b', nnrc_core_type τc Γ' b' T ->
                        nnrc_core_type τc Γ' (lookup_wrap b' ls) T)
      /\ (forall kv, In kv ls ->
                     exists κ τr pf τv,
                       T = Coll (Rec κ τr pf) /\ tdot τr (fst kv) = Some τv).
    Proof.
      intros cst. revert T.
      induction ls as [|kv ls IHls] using rev_ind; intros T typ.
      - split; [exact typ| ]. split; [trivial|intros kv []].
      - apply join_swap_constants_snoc in cst. destruct cst as [cst ck].
        rewrite join_swap_wrap_snoc in typ.
        inversion typ as [| | |? ? ? ? ? ? ? top ts tv| | | | | ]; subst.
        inversion top; subst.
        destruct (IHls cst _ ts) as [tb [build fields]].
        split; [exact tb| ]. split.
        + intros Γ' b' tb'.
          rewrite join_swap_wrap_snoc.
          econstructor; [eassumption|apply build; exact tb'| ].
          eapply join_swap_type_free_vars; [ |exact tv].
          destruct ck as [[d e]|[d e]]; rewrite e; intros ? [].
        + intros kv' inn. apply in_app_or in inn.
          destruct inn as [inn|[?|[]]]; [apply fields; trivial| ].
          subst kv'. do 4 eexists. split; [reflexivity|eassumption].
    Qed.

    (** The two joins have the same type and, evaluated, the same rows *)
    Lemma join_swap_joins (a:string) (k1 k2:string) (x h0 y r:var)
          (b e:nnrc) (ls:list (string*nnrc)) τc Γ T :
      x <> h0 -> x <> y -> h0 <> y ->
      ~ In x (nnrc_free_vars b) -> ~ In h0 (nnrc_free_vars b) ->
      Forall (fun kv => join_swap_constant (snd kv)) ls ->
      let j :=
          NNRCUnop OpFlatten
            (NNRCFor x (NNRCGetConstant a)
               (NNRCEither (NNRCUnop (OpDot k1) (NNRCVar x))
                  h0 (NNRCUnop OpFlatten
                        (NNRCFor y
                           (lookup_wrap
                              (NNRCBinop (OpBagLookup k2) b
                                         (NNRCUnop OpLeft (NNRCVar h0))) ls)
                           e))
                  r (NNRCConst (dcoll nil)))) in
      let j' :=
          NNRCUnop OpFlatten
            (NNRCFor y (lookup_wrap b ls)
               (NNRCEither (NNRCUnop (OpDot k2) (NNRCVar y))
                  h0 (NNRCUnop OpFlatten
                        (NNRCFor x (NNRCBinop (OpBagLookup k1)
                                              (NNRCGetConstant a)
                                              (NNRCUnop OpLeft (NNRCVar h0)))
                                 e))
                  r (NNRCConst (dcoll nil)))) in
      nnrc_core_type τc Γ j T ->
      nnrc_core_type τc Γ j' T
      /\ (forall cenv env,
             bindings_type cenv τc ->
             bindings_type env Γ ->
             exists l l',
               nnrc_core_eval brand_relation_brands cenv env j = Some (dcoll l)
               /\ nnrc_core_eval brand_relation_brands cenv env j'
                  = Some (dcoll l')
               /\ Permutation l l').
    Proof.
      intros xh xy hy xb hb cst j j' typ.
      unfold j in typ.
      (* typing of the join *)
      inversion typ as [| | | |? ? ? ? ? top tfor| | | | ]; subst; clear typ.
      inversion top; subst; clear top.
      inversion tfor as [| | | | | |? ? ? ? ? ? tget teither| | ];
        subst; clear tfor.
      inversion teither as [| | | | | | | |? ? ? ? ? ? ? ? ? tdotx tleft tright];
        subst; clear teither.
      inversion tdotx as [| | | |? ? ? ? ? dotop tvx| | | | ]; subst; clear tdotx.
      inversion dotop; subst; clear dotop.
      inversion tvx as [|? ? ? lx| | | | | | | ]; subst; clear tvx.
      simpl in lx.
      match type of lx with
      | (if ?q then _ else _) = _ =>
        destruct q as [_|neq]; [ |elim neq; reflexivity]
      end.
      injection lx as lx; subst.
      inversion tleft as [| | | |? ? ? ? ? top tfor| | | | ]; subst; clear tleft.
      inversion top; subst; clear top.
      inversion tfor as [| | | | | |? ? ? ? ? ? twb te| | ]; subst; clear tfor.
      destruct (join_swap_wrap_type _ _ _ _ _ cst twb) as [tlk [build lsf]].
      inversion tlk as [| | |? ? ? ? ? ? ? bop tb tlh| | | | | ]; subst; clear tlk.
      inversion bop; subst; clear bop.
      inversion tlh as [| | | |? ? ? ? ? lop tvh| | | | ]; subst; clear tlh.
      inversion lop; subst; clear lop.
      inversion tvh as [|? ? ? lh| | | | | | | ]; subst; clear tvh.
      simpl in lh.
      match type of lh with
      | (if ?q then _ else _) = _ =>
        destruct q as [_|neq]; [ |elim neq; reflexivity]
      end.
      injection lh as lh; subst.
      match goal with
      | [H:proj1_sig (Coll ?a) = Coll₀ (proj1_sig ?c) |- _] =>
        assert (a = c) by (apply rtype_fequal; simpl in H; congruence);
          clear H; subst a
      end.
      match goal with
      | [H:proj1_sig ?a = Coll₀ (proj1_sig ?c) |- _] =>
        assert (a = Coll c) by (apply rtype_fequal; simpl; exact H);
          clear H; subst a
      end.
      match type of tb with
      | nnrc_core_type _ _ _ (Coll (Rec ?kb ?tyb ?pfb)) =>
        match goal with
        | [H:Rec₀ _ _ = proj1_sig ?a |- _] =>
          assert (a = Rec kb tyb pfb)
            by (apply rtype_fequal; simpl; symmetry; exact H);
            clear H; subst a
        end
      end.
      match goal with
      | [H1:tdot _ k1 = Some _, H2:tdot _ k2 = Some _ |- _] =>
        rename H1 into dot1, H2 into dot2
      end.
      (* b is typed outside of the loop on x *)
      match type of tb with
      | nnrc_core_type _ _ _ ?R => assert (tb0:nnrc_core_type τc Γ b R)
      end.
      { eapply join_swap_type_free_vars; [ |exact tb].
        intros v inn; simpl.
        join_swap_if ee; [elim hb; rewrite <- ee; trivial| ].
        join_swap_if ee'; [elim xb; rewrite <- ee'; trivial| ].
        reflexivity. }
      match type of te with
      | nnrc_core_type _ ((y,?ty)::(h0,?th)::(x,?tx)::Γ) e ?te' =>
        assert (te2:nnrc_core_type τc ((x,tx)::(h0,th)::(y,ty)::Γ) e te')
      end.
      { eapply join_swap_type_free_vars; [ |exact te].
        intros v _; simpl.
        repeat match goal with
               | |- context [if ?q then _ else _] => destruct q
               end; trivial; unfold equiv, complement in *; subst; congruence. }
      split.
      { unfold j'.
        econstructor; [apply type_OpFlatten| ].
        econstructor; [apply build; exact tb0| ].
        eapply type_cNNRCEither.
        - eapply type_cNNRCUnop.
          2: { apply type_cNNRCVar. simpl.
               join_swap_if ne; [reflexivity|elim ne; reflexivity]. }
          apply type_OpDot; exact dot2.
        - eapply type_cNNRCUnop; [apply type_OpFlatten| ].
          eapply type_cNNRCFor; [ |exact te2].
          eapply type_cNNRCBinop.
          2: { eapply join_swap_type_free_vars; [ |exact tget]. intros ? []. }
          2: { eapply type_cNNRCUnop; [apply type_OpLeft| ].
               apply type_cNNRCVar. simpl.
               join_swap_if ne; [reflexivity|elim ne; reflexivity]. }
          apply type_OpBagLookup; exact dot1.
        - eapply join_swap_type_free_vars; [ |exact tright]. intros ? []. }
      intros cenv env bc be.
      destruct (typed_nnrc_core_yields_typed_data _ _ _ _ bc be tget)
        as [da [eva dta]].
      destruct (typed_nnrc_core_yields_typed_data _ _ _ _ bc be tb0)
        as [db [evb dtb]].
      assert (colls:forall d τe,
                 data_type d (Coll τe) ->
                 exists l, d = dcoll l /\ forall z, In z l -> data_type z τe).
      { intros d τe dt. invcs dt. rtype_equalizer; subst.
        repeat match goal with
               | [H:proj1_sig _ = Coll₀ (proj1_sig _) |- _] =>
                 apply Coll_right_inv in H; subst
               end.
        eexists; split; [reflexivity| ].
        apply Forall_forall; assumption. }
      destruct (colls _ _ dta) as [la [? tla]]; subst da.
      destruct (colls _ _ dtb) as [lb [? tlb]]; subst db.
      assert (geta:forall en,
                 nnrc_core_eval brand_relation_brands cenv en
                                (NNRCGetConstant a) = Some (dcoll la))
        by (intros en; exact eva).
      (* the keys of the rows of the two tables *)
      assert (keys:forall d τs s τh τo,
                 data_type d (Rec (fst τs) (snd τs) s) ->
                 tdot (snd τs) τh = Some τo ->
                 exists rr z, d = drec rr /\ edot rr τh = Some z
                              /\ data_type z τo).
      { intros d [kk tl] s kn τo dt dot. simpl in *.
        destruct (typed_record_has_field dot dt) as [rr [z [? ez]]]; subst d.
        exists rr, z. split; [reflexivity|split; [exact ez| ]].
        eapply dtrec_edot_parts; eauto. }
      assert (fa:forall d, In d la ->
                 exists rr, d = drec rr
                            /\ ((exists u, edot rr k1 = Some (dleft u)
                                           /\ data_type u τ₁0)
                                \/ (exists w, edot rr k1 = Some (dright w)))).
      { intros d inn.
        destruct (keys d (k,τ') pf k1 _ (tla d inn) dot1)
          as [rr [z [? [ez tz]]]].
        exists rr; split; [assumption| ].
        apply data_type_Either_inv in tz.
        destruct tz as [[u [? tu]]|[w [? tw]]]; subst z; eauto. }
      assert (fb:forall d, In d lb ->
                 exists rr, d = drec rr
                            /\ ((exists u, edot rr k2 = Some (dleft u)
                                           /\ data_type u τ₁0)
                                \/ (exists w, edot rr k2 = Some (dright w)))).
      { intros d inn.
        destruct (keys d (k0,τr0) pf0 k2 _ (tlb d inn) dot2)
          as [rr [z [? [ez tz]]]].
        exists rr; split; [assumption| ].
        apply data_type_Either_inv in tz.
        destruct tz as [[u [? tu]]|[w [? tw]]]; subst z; eauto. }
      assert (fls:forall kv d, In kv ls -> In d lb ->
                               join_swap_has_field (fst kv) d).
      { intros kv d inkv ind.
        destruct (lsf kv inkv) as [κ [τs [ps [τv [eqt dot]]]]].
        assert (eqr:Rec k0 τr0 pf0 = Rec κ τs ps).
        { apply rtype_fequal. apply (f_equal (@proj1_sig _ _)) in eqt.
          simpl in eqt. injection eqt as eqt. simpl. congruence. }
        pose proof (tlb d ind) as dt. rewrite eqr in dt.
        destruct (typed_record_has_field dot dt) as [rr [z [? ez]]].
        exists rr, z; auto. }
      set (lb' := filter (join_swap_test (h:=brand_relation_brands) ls) lb).
      set (hv := fun d : data =>
                   match d with
                   | drec rr =>
                     match edot rr k1 with
                     | Some (dleft u) => u
                     | _ => dunit
                     end
                   | _ => dunit
                   end).
      set (Mb := fun dx dy : data =>
                   match dx with
                   | drec rr =>
                     match edot rr k1 with
                     | Some (dleft u) => join_swap_key k2 (dleft u) dy
                     | _ => false
                     end
                   | _ => false
                   end).
      set (val := fun dx dy : data =>
                    match nnrc_core_eval brand_relation_brands cenv
                                         ((y,dy)::(h0,hv dx)::(x,dx)::env) e with
                    | Some (dcoll z) => z
                    | _ => nil
                    end).
      assert (eve:forall dx dy u,
                 In dx la -> In dy lb -> data_type u τ₁0 -> hv dx = u ->
                 nnrc_core_eval brand_relation_brands cenv
                                ((y,dy)::(h0,u)::(x,dx)::env) e
                 = Some (dcoll (val dx dy))).
      { intros dx dy u inx iny tu hu.
        assert (bt:bindings_type ((y,dy)::(h0,u)::(x,dx)::env)
                                 ((y,Rec k0 τr0 pf0)::(h0,τ₁0)
                                                  ::(x,Rec k τ' pf)::Γ)).
        { constructor; [split; [reflexivity|apply tlb; exact iny]| ].
          constructor; [split; [reflexivity|exact tu]| ].
          constructor; [split; [reflexivity|apply tla; exact inx]|exact be]. }
        destruct (typed_nnrc_core_yields_typed_data _ _ _ _ bc bt te)
          as [z [ez tz]].
        destruct (colls _ _ tz) as [lz [? _]]; subst z.
        unfold val. rewrite hu, ez. reflexivity. }
      assert (evb':forall en,
                 lookup_equiv_on (nnrc_free_vars b) en env ->
                 nnrc_core_eval brand_relation_brands cenv en b
                 = Some (dcoll lb)).
      { intros en eqq. rewrite <- evb.
        apply nnrc_core_eval_lookup_equiv_on; exact eqq. }
      exists (flat_map (fun dx => flat_map (val dx) (filter (Mb dx) lb')) la).
      exists (flat_map (fun dy => flat_map (fun dx => val dx dy)
                                        (filter (fun dx => Mb dx dy) la)) lb').
      split; [ |split].
      - unfold j.
        apply join_swap_flat_for with (l:=la); [apply geta| ].
        intros dx inx.
        destruct (fa dx inx) as [rr [eqx [[u [ex tu]]|[w ex]]]].
        + assert (hu:hv dx = u) by (unfold hv; rewrite eqx, ex; reflexivity).
          rewrite (join_swap_either _ _ _ _ _ _ _ _ _ (dleft u))
            by (eapply join_swap_field; eassumption).
          apply join_swap_flat_for with (l:=filter (Mb dx) lb').
          * assert (eqf:filter (Mb dx) lb'
                        = filter (join_swap_test (h:=brand_relation_brands) ls)
                                 (filter (join_swap_key k2 (dleft u)) lb)).
            { unfold lb'. rewrite !join_swap_filter_filter.
              apply filter_ext; intros d _.
              unfold Mb. rewrite eqx, ex. apply andb_comm. }
            rewrite eqf.
            apply join_swap_wrap_eval; [exact cst| | ].
            { intros kv d inkv ind. apply filter_In in ind.
              apply fls; [exact inkv|apply ind]. }
            apply join_swap_lookup_eval.
            -- apply evb'. intros v inn; simpl.
               join_swap_if ee; [elim hb; rewrite <- ee; trivial| ].
               join_swap_if ee'; [elim xb; rewrite <- ee'; trivial| ].
               reflexivity.
            -- cbn [nnrc_core_eval lookup].
               join_swap_if ne'; [reflexivity|elim ne'; reflexivity].
            -- intros d ind. destruct (fb d ind) as [r2 [? [[? [? _]]|[? ?]]]];
                               red; eauto.
          * intros dy iny.
            apply filter_In in iny. destruct iny as [iny _].
            apply filter_In in iny. destruct iny as [iny _].
            apply eve; trivial.
        + rewrite (join_swap_either _ _ _ _ _ _ _ _ _ (dright w))
            by (eapply join_swap_field; eassumption).
          assert (none:filter (Mb dx) lb' = nil).
          { clear -eqx ex. unfold Mb. rewrite eqx, ex.
            induction lb'; simpl; trivial. }
          rewrite none. reflexivity.
      - unfold j'.
        apply join_swap_flat_for with (l:=lb').
        { apply join_swap_wrap_eval; [exact cst|exact fls|exact evb]. }
        intros dy iny'.
        assert (iny:In dy lb) by (apply filter_In in iny'; apply iny').
        destruct (fb dy iny) as [rr [eqy [[u [ey tu]]|[w ey]]]].
        + rewrite (join_swap_either _ _ _ _ _ _ _ _ _ (dleft u))
            by (eapply join_swap_field; eassumption).
          assert (eqf:filter (fun dx => Mb dx dy) la
                      = filter (join_swap_key k1 (dleft u)) la).
          { apply filter_ext; intros d ind.
            destruct (fa d ind) as [r1 [? [[u1 [e1 _]]|[w1 e1]]]]; subst d;
              unfold Mb, join_swap_key; rewrite e1; [rewrite eqy, ey| ].
            - destruct (data_eq_dec (dleft u) (dleft u1));
                destruct (data_eq_dec (dleft u1) (dleft u)); congruence.
            - destruct (data_eq_dec (dright w1) (dleft u)); congruence. }
          apply join_swap_flat_for
            with (l:=filter (fun dx => Mb dx dy) la).
          * rewrite eqf. apply join_swap_lookup_eval.
            -- apply geta.
            -- cbn [nnrc_core_eval lookup].
               join_swap_if ne'; [reflexivity|elim ne'; reflexivity].
            -- intros d ind.
               destruct (fa d ind) as [r1 [? [[? [? _]]|[? ?]]]]; red; eauto.
          * intros dx inx. rewrite eqf in inx. apply filter_In in inx.
            destruct inx as [inx mx].
            assert (hu:hv dx = u).
            { destruct (fa dx inx) as [r1 [? [[u1 [e1 _]]|[w1 e1]]]]; subst dx;
                unfold join_swap_key in mx; rewrite e1 in mx.
              - destruct (data_eq_dec (dleft u1) (dleft u)); [ |discriminate].
                unfold hv; rewrite e1. congruence.
              - destruct (data_eq_dec (dright w1) (dleft u));
                  [congruence|discriminate]. }
            rewrite <- (eve dx dy u inx iny tu hu).
            apply nnrc_core_eval_lookup_equiv_prop; trivial.
            intros v; simpl.
            repeat match goal with
                   | |- context [if ?q then _ else _] => destruct q
                   end; trivial; unfold equiv, complement in *; subst; congruence.
        + rewrite (join_swap_either _ _ _ _ _ _ _ _ _ (dright w))
            by (eapply join_swap_field; eassumption).
          assert (none:filter (fun dx => Mb dx dy) la = nil).
          { assert (no:forall d, Mb d dy = false).
            { intros d. unfold Mb, join_swap_key. rewrite eqy, ey.
              destruct d; trivial. destruct (edot l k1) as [z| ]; trivial.
              destruct z; trivial. }
            clear -no. induction la as [|d l IHl]; simpl; trivial.
            rewrite no; exact IHl. }
          rewrite none. reflexivity.
      - rewrite (flat_map_ext
                   (fun dx => flat_map (val dx) (filter (Mb dx) lb'))
                   (fun dx => flat_map (fun dy => if Mb dx dy
                                               then val dx dy else nil) lb'))
          by (intros; apply join_swap_flat_map_filter).
        rewrite (flat_map_ext
                   (fun dy => flat_map (fun dx => val dx dy)
                                    (filter (fun dx => Mb dx dy) la))
                   (fun dy => flat_map (fun dx => if Mb dx dy
                                               then val dx dy else nil) la))
          by (intros dy;
              apply (join_swap_flat_map_filter
                       (fun dx => Mb dx dy) (fun dx => val dx dy))).
        apply join_swap_flat_map_swap.
    Qed.

    Lemma join_swap_inv j j' :
      join_swap j = Some j' ->
      exists a k1 k2 x h0 y r b e ls,
        j = NNRCUnop OpFlatten
              (NNRCFor x (NNRCGetConstant a)
                 (NNRCEither (NNRCUnop (OpDot k1) (NNRCVar x))
                    h0 (NNRCUnop OpFlatten
                          (NNRCFor y
                             (lookup_wrap
                                (NNRCBinop (OpBagLookup k2) b
                                           (NNRCUnop OpLeft (NNRCVar h0))) ls)
                             e))
                    r (NNRCConst (dcoll nil))))
        /\ j' = NNRCUnop OpFlatten
                  (NNRCFor y (lookup_wrap b ls)
                     (NNRCEither (NNRCUnop (OpDot k2) (NNRCVar y))
                        h0 (NNRCUnop OpFlatten
                              (NNRCFor x
                                 (NNRCBinop (OpBagLookup k1)
                                            (NNRCGetConstant a)
                                            (NNRCUnop OpLeft (NNRCVar h0)))
                                 e))
                        r (NNRCConst (dcoll nil))))
        /\ x <> h0 /\ x <> y /\ h0 <> y
        /\ ~ In x (nnrc_free_vars b) /\ ~ In h0 (nnrc_free_vars b)
        /\ Forall (fun kv => join_swap_constant (snd kv)) ls.
    Proof.
      unfold join_swap.
      intros eqq.
      repeat (match type of eqq with
              | context [match ?z with _ => _ end] =>
                is_var z; destruct z; try discriminate eqq
              end; cbv iota in eqq).
      match type of eqq with
      | context [join_chain ?h1 ?w] =>
        destruct (join_chain h1 w) as [[[b k2] ls]| ] eqn:chain;
          [ |discriminate eqq]
      end.
      match type of eqq with
      | (if ?c then _ else _) = _ => destruct c eqn:test; [ |discriminate eqq]
      end.
      injection eqq as eqq; subst j'.
      repeat rewrite andb_true_iff in test.
      destruct test as [[[[[[ex _] xh] xy] hy] xb] hb].
      apply String.eqb_eq in ex.
      apply negb_true_iff in xh; apply String.eqb_neq in xh.
      apply negb_true_iff in xy; apply String.eqb_neq in xy.
      apply negb_true_iff in hy; apply String.eqb_neq in hy.
      assert (nin:forall z zs, negb (existsb (String.eqb z) zs) = true ->
                               ~ In z zs).
      { intros z zs n inn. apply negb_true_iff in n.
        assert (existsb (String.eqb z) zs = true)
          by (apply existsb_exists; exists z; split;
              [exact inn|apply String.eqb_refl]).
        congruence. }
      apply nin in xb; apply nin in hb.
      apply join_swap_chain in chain. destruct chain as [ew cst].
      subst.
      do 10 eexists.
      split; [reflexivity| ].
      split; [reflexivity| ].
      repeat split; trivial.
    Qed.

    Lemma tgroup_join_swap_arrow (t:var) (g:string) (j j' body:nnrc) :
      join_swap j = Some j' ->
      perm_use t g body = true ->
      tnnrc_rewrites_to (NNRCFor t (NNRCGroupBy g nil j) body)
                        (NNRCFor t (NNRCGroupBy g nil j') body).
    Proof.
      intros swap use τc Γ T typ.
      unfold nnrc_type in typ. cbn [nnrc_to_nnrc_base] in typ.
      inversion typ as [| | | | | |? ? ? ? ? ? tgb tbody| | ]; subst.
      clear typ.
      match type of tgb with
      | nnrc_core_type _ _ _ (Coll ?tg) => rename tg into τg
      end.
      assert (tgb':nnrc_type τc Γ (NNRCGroupBy g nil j) (Coll τg))
        by exact tgb.
      apply type_NNRCGroupBy_inv in tgb'.
      destruct tgb' as [κ [τl [pfl [eqg [subk tj]]]]].
      unfold nnrc_type in tj.
      destruct (join_swap_inv j j' swap)
        as [a [k1 [k2 [x [h0 [y [r [b [e [ls [ej [ej' [xh [xy [hy [xb [hb cst]]]]]]]]]]]]]]]]].
      clear swap.
      (* the two joins *)
      assert (joins:
                nnrc_core_type τc Γ (nnrc_to_nnrc_base j') (Coll (Rec κ τl pfl))
                /\ (forall cenv env,
                       bindings_type cenv τc ->
                       bindings_type env Γ ->
                       exists l l',
                         nnrc_core_eval brand_relation_brands cenv env
                                        (nnrc_to_nnrc_base j) = Some (dcoll l)
                         /\ nnrc_core_eval brand_relation_brands cenv env
                                           (nnrc_to_nnrc_base j')
                            = Some (dcoll l')
                         /\ Permutation l l')).
      { rewrite ej in tj |- *. rewrite ej'.
        cbn [nnrc_to_nnrc_base] in tj |- *.
        rewrite !join_swap_wrap_base in * by exact cst.
        cbn [nnrc_to_nnrc_base] in tj |- *.
        apply join_swap_joins; trivial;
          rewrite <- nnrc_to_nnrc_base_free_vars_same; assumption. }
      destruct joins as [tj' evs].
      split.
      - unfold nnrc_type. cbn [nnrc_to_nnrc_base].
        econstructor; [ |exact tbody].
        assert (tg':nnrc_type τc Γ (NNRCGroupBy g nil j')
                              (GroupBy_type g nil κ τl pfl))
          by (apply type_NNRCGroupBy; [exact subk|exact tj']).
        rewrite <- eqg in tg'. exact tg'.
      - intros cenv env bc be.
        destruct (evs cenv env bc be) as [l [l' [ev [ev' perm]]]].
        assert (rows:forall d, In d l -> exists rr, d = drec rr).
        { intros d inn.
          destruct (typed_nnrc_core_yields_typed_data _ _ _ _ bc be tj)
            as [z [ez tz]].
          rewrite ev in ez. injection ez as ez; subst z.
          invcs tz. rtype_equalizer; subst.
          repeat match goal with
                 | [H:proj1_sig _ = Coll₀ (proj1_sig _) |- _] =>
                   apply Coll_right_inv in H; subst
                 end.
          match goal with
          | [F:Forall _ l |- _] =>
            rewrite Forall_forall in F; specialize (F d inn)
          end.
          match goal with
          | [F:data_type d ?R |- _] =>
            destruct R as [R0 wf]; simpl in *; subst R0; inversion F; subst
          end; eauto. }
        assert (rows':forall d, In d l' -> exists rr, d = drec rr).
        { intros d inn. apply rows.
          eapply Permutation_in; [symmetry; exact perm|exact inn]. }
        unfold nnrc_eval. cbn [nnrc_to_nnrc_base nnrc_core_eval].
        rewrite !join_swap_group_by_eval.
        rewrite ev, ev'.
        rewrite (join_swap_group_nil g l rows).
        rewrite (join_swap_group_nil g l' rows').
        destruct l as [|d l].
        { apply Permutation_nil in perm. subst l'. reflexivity. }
        destruct l' as [|d' l'].
        { apply Permutation_sym, Permutation_nil in perm. discriminate perm. }
        cbn [lift lift_map].
        rewrite (join_swap_perm_use
                   t g (d::l) (d'::l') cenv body perm use
                   ((t, drec ((g, dcoll (d::l)) :: nil)) :: env)
                   ((t, drec ((g, dcoll (d'::l')) :: nil)) :: env)).
        + reflexivity.
        + split; [ |split].
          * intros v nv; simpl.
            join_swap_if ee; [elim nv; exact ee|reflexivity].
          * simpl. join_swap_if ne; [reflexivity|elim ne; reflexivity].
          * simpl. join_swap_if ne; [reflexivity|elim ne; reflexivity].
    Qed.

    Lemma tgroup_join_swap_fun_correctness (e:nnrc) :
      tnnrc_rewrites_to e (tgroup_join_swap_fun e).
    Proof.
      destruct e as [ | | | | | |t e1 body| | | ]; try reflexivity.
      destruct e1 as [ | | | | | | | | |g keys j]; try reflexivity.
      destruct keys as [|k keys]; try reflexivity.
      unfold tgroup_join_swap_fun.
      destruct (join_swap j) as [j'| ] eqn:swap; try reflexivity.
      destruct (perm_use t g body) eqn:use; try reflexivity.
      apply tgroup_join_swap_arrow; trivial.
    Qed.

  End correctness.

  (** ** The optimizer step *)
  Section step.

    Definition tgroup_join_swap_step {fruntime:foreign_runtime}
      := mkOptimizerStep
           "group/join swap" (* name *)
           "Swaps the two loops of a join whose result is only summed or counted, to start from the filtered table" (* description *)
           "tgroup_join_swap_fun" (* lemma name *)
           tgroup_join_swap_fun (* lemma *).

    Definition tgroup_join_swap_step_correct {model:basic_model}
      := mkOptimizerStepModel tgroup_join_swap_step tgroup_join_swap_fun_correctness.

  End step.

  (** ** Examples *)
  Section examples.
    Context {fruntime:foreign_runtime}.
    Local Open Scope string_scope.

    Local Notation V x := (NNRCVar x).
    Local Notation T x := (NNRCGetConstant x).
    Local Notation dot a e := (NNRCUnop (OpDot a) e).
    Local Notation str s := (NNRCConst (dstring s)).
    Local Notation lookup_ k s v := (NNRCBinop (OpBagLookup k) s v).
    Local Notation left_ e := (NNRCUnop OpLeft e).
    Local Notation flatten e := (NNRCUnop OpFlatten e).
    Local Notation empty := (NNRCConst (dcoll nil)).

    (* [flatten { either x.partkey (h => flatten { e | y in wb }) (r => {})
                | x in outer }] *)
    Definition join_swap_ex (x y:var) (outer wb:nnrc) : nnrc :=
      flatten
        (NNRCFor
           x outer
           (NNRCEither
              (dot "partkey" (V x))
              "h" (flatten
                     (NNRCFor
                        y wb
                        (NNRCUnop
                           OpBag (NNRCUnop (OpRec "price") (dot "price" (V x))))))
              "r" empty)).

    (* the lines of the parts of one brand, by part *)
    Definition join_swap_ex_wb : nnrc :=
      lookup_ "brand" (lookup_ "partkey" (T "part") (left_ (V "h")))
              (left_ (str "B23")).

    Definition join_swap_ex_join : nnrc :=
      join_swap_ex "x" "y" (T "lineitem") join_swap_ex_wb.

    Definition join_swap_ex_swapped : nnrc :=
      flatten
        (NNRCFor
           "y" (lookup_ "brand" (T "part") (left_ (str "B23")))
           (NNRCEither
              (dot "partkey" (V "y"))
              "h" (flatten
                     (NNRCFor
                        "x" (lookup_ "partkey" (T "lineitem") (left_ (V "h")))
                        (NNRCUnop
                           OpBag (NNRCUnop (OpRec "price") (dot "price" (V "x"))))))
              "r" empty)).

    (* [sum { r.price | r in t.g }] *)
    Definition join_swap_ex_sum : nnrc :=
      NNRCUnop
        OpNatSum
        (flatten
           (NNRCFor "r" (dot "g" (V "t")) (NNRCUnop OpBag (dot "price" (V "r"))))).

    Definition join_swap_ex_query (j body:nnrc) : nnrc :=
      NNRCFor "t" (NNRCGroupBy "g" nil j) body.

    (* TPC-H q17 in small *)
    Example group_join_swap_q17 :
      tgroup_join_swap_fun (join_swap_ex_query join_swap_ex_join join_swap_ex_sum)
      = join_swap_ex_query join_swap_ex_swapped join_swap_ex_sum.
    Proof. reflexivity. Qed.

    (* the result is not swapped again *)
    Example group_join_swap_twice :
      let e := join_swap_ex_query join_swap_ex_swapped join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_no_constant_lookup :
      let j := join_swap_ex "x" "y" (T "lineitem")
                            (lookup_ "partkey" (T "part") (left_ (V "h"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_not_a_table :
      let j := join_swap_ex "x" "y" (V "lines") join_swap_ex_wb in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_keyed_not_innermost :
      let j := join_swap_ex
                 "x" "y" (T "lineitem")
                 (lookup_ "partkey"
                          (lookup_ "brand" (T "part") (left_ (str "B23")))
                          (left_ (V "h"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_variable_key :
      let j := join_swap_ex
                 "x" "y" (T "lineitem")
                 (lookup_ "brand" (lookup_ "partkey" (T "part") (left_ (V "h")))
                          (left_ (V "brand"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_grouping_key :
      let e := NNRCFor "t" (NNRCGroupBy "g" ("price"::nil) join_swap_ex_join)
                       join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_returns_group :
      let e := join_swap_ex_query join_swap_ex_join (dot "g" (V "t")) in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_first_of_group :
      let e := join_swap_ex_query
                 join_swap_ex_join
                 (NNRCBinop OpBagNth (dot "g" (V "t")) (NNRCConst (dnat 0%Z))) in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_float_sum :
      let e := join_swap_ex_query
                 join_swap_ex_join
                 (NNRCUnop
                    OpFloatSum
                    (NNRCFor "r" (dot "g" (V "t")) (dot "price" (V "r")))) in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_same_variable :
      let j := join_swap_ex "x" "x" (T "lineitem") join_swap_ex_wb in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    Example group_join_swap_inner_table_reads_x :
      let j := join_swap_ex
                 "x" "y" (T "lineitem")
                 (lookup_ "brand"
                          (lookup_ "partkey" (dot "parts" (V "x")) (left_ (V "h")))
                          (left_ (str "B23"))) in
      let e := join_swap_ex_query j join_swap_ex_sum in
      tgroup_join_swap_fun e = e.
    Proof. reflexivity. Qed.

    (* evaluation on two constant tables: the two joins give the same rows in
       another order, the two queries the same value *)
    Definition join_swap_ex_tables : bindings :=
      let line k n :=
          drec (("partkey", dleft (dnat k)) :: ("price", dnat n) :: nil) in
      let part b k :=
          drec (("brand", dleft (dstring b)) :: ("partkey", dleft (dnat k)) :: nil) in
      ("lineitem",
       dcoll (line 1%Z 10%Z :: line 2%Z 20%Z :: line 1%Z 30%Z :: line 3%Z 40%Z :: nil))
        :: ("part",
            dcoll (part "B23" 2%Z :: part "B23" 1%Z :: part "B45" 3%Z :: nil))
        :: nil.

    Example group_join_swap_eval_joins (h:brand_relation_t) :
      let price n := drec (("price", dnat n) :: nil) in
      @nnrc_eval _ h join_swap_ex_tables nil join_swap_ex_join
      = Some (dcoll (price 10%Z :: price 20%Z :: price 30%Z :: nil))
      /\ @nnrc_eval _ h join_swap_ex_tables nil join_swap_ex_swapped
         = Some (dcoll (price 20%Z :: price 10%Z :: price 30%Z :: nil)).
    Proof. split; reflexivity. Qed.

    Example group_join_swap_eval_queries (h:brand_relation_t) :
      let e := join_swap_ex_query join_swap_ex_join join_swap_ex_sum in
      @nnrc_eval _ h join_swap_ex_tables nil e = Some (dcoll (dnat 60%Z :: nil))
      /\ @nnrc_eval _ h join_swap_ex_tables nil (tgroup_join_swap_fun e)
         = Some (dcoll (dnat 60%Z :: nil)).
    Proof. split; reflexivity. Qed.

  End examples.

End NNRCJoinSwap.
