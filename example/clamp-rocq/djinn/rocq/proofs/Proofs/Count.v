(** Proofs/Count.v — a helper of `Proofs.v`: the invariant of `count_negative`'s loop. *)
From Stdlib Require Import ZArith List Lia.
Require Import ClampDemo.Primitives.
Import Primitives.
Require Import ClampDemo.Vocab.
Require Import ClampDemo.Code_Funs.
Import Code_Funs.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope Primitives_scope.

Definition neg (y : i32) : bool := djinn_decide (to_Z y < 0).

Lemma firstn_snoc {A} (l : list A) k x :
  nth_error l k = Some x -> firstn (S k) l = firstn k l ++ [x].
Proof.
  revert k; induction l as [|a l IH]; intros [|k] H; simpl in *; try discriminate.
  - injection H as ->; reflexivity.
  - rewrite (IH k H); reflexivity.
Qed.

Lemma filter_firstn_le (l : list i32) k : (length (filter neg (firstn k l)) <= k)%nat.
Proof.
  pose proof (filter_length_le neg (firstn k l)).
  pose proof (firstn_le_length k l). lia.
Qed.

(** The loop's invariant: `count` is the number of negatives before `i`. *)
Lemma count_loop (v : slice i32) : forall n count i,
  (Z.to_nat (to_Z i) <= length (slice_to_list v))%nat ->
  (length (slice_to_list v) - Z.to_nat (to_Z i) < n)%nat ->
  to_Z count = Z.of_nat (length (filter neg (firstn (Z.to_nat (to_Z i)) (slice_to_list v)))) ->
  exists r, solution_count_negative_loop n v count i = Ok r /\
            to_Z r = Z.of_nat (length (filter neg (slice_to_list v))).
Proof.
  intros n; induction n as [|n IH]; intros count i Hi Hn Hc; [lia|].
  pose proof (to_Z_bounds i) as Bi; simpl in Bi; unfold usize_min in Bi.
  pose proof (slice_len_bound v) as Bv.
  cbn [solution_count_negative_loop].
  destruct (i s< slice_len v) eqn:Elt; zify_cmp; rewrite slice_len_spec in Elt.
  - (* in bounds: one more step *)
    destruct (nth_error (slice_to_list v) (Z.to_nat (to_Z i))) as [x|] eqn:Ex;
      [| apply nth_error_None in Ex; lia].
    unfold slice_index_usize; fold (slice_to_list v); rewrite Ex; cbn [bind].
    pose proof (filter_firstn_le (slice_to_list v) (Z.to_nat (to_Z i))).
    assert (Hrest : forall c1 : usize,
      to_Z c1 = Z.of_nat (length (filter neg (firstn (S (Z.to_nat (to_Z i))) (slice_to_list v)))) ->
      exists r, (i3 <- usize_add i 1%usize; solution_count_negative_loop n v c1 i3) = Ok r /\
                to_Z r = Z.of_nat (length (filter neg (slice_to_list v)))).
    { intros c1 Hc1.
      destruct (usize_add_ok i 1%usize) as [i3 [-> Hi3]]; [simpl; lia|].
      cbn [bind].
      apply IH; rewrite Hi3; simpl (to_Z 1%usize); [lia | lia |].
      replace (Z.to_nat (to_Z i + 1)) with (S (Z.to_nat (to_Z i))) by lia; exact Hc1. }
    rewrite (firstn_snoc _ _ _ Ex), filter_app, length_app in Hrest.
    simpl filter in Hrest; unfold neg at 2 in Hrest.
    destruct (x s< 0%i32) eqn:Ex0; rewrite ltb_spec in Ex0; simpl (to_Z 0%i32) in Ex0; zify_cmp.
    + rewrite djinn_decide_true in Hrest by exact Ex0; simpl length in Hrest.
      destruct (usize_add_ok count 1%usize) as [c1 [-> Hc1]]; [simpl; lia|].
      cbn [bind]. apply Hrest; simpl (to_Z 1%usize) in Hc1; lia.
    + rewrite djinn_decide_false in Hrest by lia; simpl length in Hrest.
      cbn [bind]. apply Hrest; lia.
  - (* out of bounds: the loop is done *)
    exists count; split; [reflexivity|].
    rewrite Hc; replace (Z.to_nat (to_Z i)) with (length (slice_to_list v)) by lia.
    rewrite firstn_all; reflexivity.
Qed.

