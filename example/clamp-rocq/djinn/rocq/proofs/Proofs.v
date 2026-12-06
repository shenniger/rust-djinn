(** Proofs.v — the implementer's file: the proofs of `example/clamp-rocq`.
    `Vocab.v` has lemmas for the Aeneas model: `scalar_ext`, `to_Z_bounds`,
    `scalar_add_ok` and kin, and the tactic `zify_cmp`. *)
From Stdlib Require Import ZArith List Lia.
Require Import ClampDemo.Primitives.
Import Primitives.
Require Import ClampDemo.Vocab.
Require Import ClampDemo.Code_Funs.
Import Code_Funs.
Require Import ClampDemo.Spec.
Require ClampDemo.Statements.
Require Import ClampDemo.Proofs.Count.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope Primitives_scope.

(** ** clamp *)

Theorem clamp_unambiguous : ClampDemo.Statements.clamp_unambiguous.
Proof.
  intros x lo hi o1 o2 (_ & [? ?] & l1 & h1 & m1) (_ & [? ?] & l2 & h2 & m2).
  apply scalar_ext.
  destruct (Z_lt_le_dec (to_Z x) (to_Z lo)); [lia|].
  destruct (Z_lt_le_dec (to_Z hi) (to_Z x)); [lia|].
  rewrite m1, m2 by lia; reflexivity.
Qed.

Theorem clamp_impl_correct : ClampDemo.Statements.clamp_impl_correct.
Proof.
  intros x lo hi Hpre; unfold spec_clamp, solution_clamp, clamp_pre in *.
  destruct (x s< lo) eqn:E1; [|destruct (x s> hi) eqn:E2];
    eexists; split; try reflexivity; zify_cmp;
    unfold clamp_spec, clamp_pre; repeat split; intros; lia.
Qed.

(** ** count_negative *)

Theorem count_negative_unambiguous : ClampDemo.Statements.count_negative_unambiguous.
Proof.
  intros v o1 o2 [_ H1] [_ H2]; apply scalar_ext; lia.
Qed.

Theorem count_negative_impl_correct : ClampDemo.Statements.count_negative_impl_correct.
Proof.
  intros v _.
  destruct (count_loop v (S (length (slice_to_list v))) 0%usize 0%usize) as [r [Hr Hrz]];
    [simpl (to_Z 0%usize); lia | simpl (to_Z 0%usize); lia | reflexivity |].
  exists (S (length (slice_to_list v))), r; split; [exact Hr|].
  split; [exact I|]. exact Hrz.
Qed.

(** ** min / max *)

Theorem min_unambiguous : ClampDemo.Statements.min_unambiguous.
Proof.
  intros a b o1 o2 (_ & ? & ? & H1) (_ & ? & ? & H2).
  apply scalar_ext; destruct H1, H2; lia.
Qed.

Theorem min_impl_correct : ClampDemo.Statements.min_impl_correct.
Proof.
  intros a b _; unfold spec_min, solution_min.
  destruct (a s<= b) eqn:E; eexists; split; try reflexivity; zify_cmp;
    unfold min_spec, min_pre; repeat split; lia.
Qed.

Theorem max_unambiguous : ClampDemo.Statements.max_unambiguous.
Proof.
  intros a b o1 o2 (_ & ? & ? & H1) (_ & ? & ? & H2).
  apply scalar_ext; destruct H1, H2; lia.
Qed.

Theorem max_impl_correct : ClampDemo.Statements.max_impl_correct.
Proof.
  intros a b _; unfold spec_max, solution_max.
  destruct (a s>= b) eqn:E; eexists; split; try reflexivity; zify_cmp;
    unfold max_spec, max_pre; repeat split; lia.
Qed.
