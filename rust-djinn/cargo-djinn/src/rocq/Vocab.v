(** Vocab.v — djinn's specification vocabulary for the Rocq backend.
    Shipped with `cargo djinn` and rewritten on every verify. TRUSTED, like
    `Primitives.v`, for its definitions. Its lemmas are proved here and
    checked again by `rocqchk`.

    What the specification language means, in Rocq. These are the
    definitions `Spec.v` and `Statements.v` are written with:
    - `djinn_decide P`: a proposition used as a `bool` (its truth, classically).
    - `djinn_at l i`: `l[i]` (only stated where `0 <= i < length l`, the
      well-formedness obligation's business; the default otherwise is never
      relied on).
    - `djinn_range l a b`: `l[a..b]`.
    - `djinn_sum`, `djinn_count`, `djinn_zrange`, `djinn_chain` (`windows(2).all`),
      `djinn_last`, `djinn_is_some`, `djinn_unwrap`.
    - `djinn_div`, `djinn_mod`: Euclidean division, as in the other backends.
    - `djinn_bmod`: the balanced residue (two's complement wrapping).

    Then lemmas that bridge the Aeneas model and these definitions, for the
    implementer's proofs: scalar extensionality, the bounds of a scalar, when
    an arithmetic operation succeeds, the boolean comparisons as `Z`
    comparisons (`zify_cmp`). *)

From Stdlib Require Import ZArith List Bool Lia ProofIrrelevance ClassicalEpsilon.
Require Import Primitives.
Import Primitives.
Import ListNotations.
Local Open Scope Z_scope.

(** * Propositions as booleans *)

Definition djinn_decide (P : Prop) : bool :=
  if excluded_middle_informative P then true else false.

Lemma djinn_decide_spec (P : Prop) : djinn_decide P = true <-> P.
Proof.
  unfold djinn_decide; destruct (excluded_middle_informative P); split; intros; auto; discriminate.
Qed.

Lemma djinn_decide_true (P : Prop) : P -> djinn_decide P = true.
Proof. apply djinn_decide_spec. Qed.

Lemma djinn_decide_false (P : Prop) : ~ P -> djinn_decide P = false.
Proof.
  unfold djinn_decide; destruct (excluded_middle_informative P); tauto.
Qed.

Lemma djinn_decide_false_iff (P : Prop) : djinn_decide P = false <-> ~ P.
Proof.
  split; [intros E H; apply djinn_decide_true in H; congruence | apply djinn_decide_false].
Qed.

(** * Defaults (for `djinn_at` and `djinn_unwrap` outside their domain) *)

Class Djinn_default (T : Type) := djinn_default : T.

#[global] Instance djinn_default_scalar (ty : scalar_ty) : Djinn_default (scalar ty) := mk_wrapped ty 0.
#[global] Instance djinn_default_i8 : Djinn_default i8 := djinn_default_scalar I8.
#[global] Instance djinn_default_i16 : Djinn_default i16 := djinn_default_scalar I16.
#[global] Instance djinn_default_i32 : Djinn_default i32 := djinn_default_scalar I32.
#[global] Instance djinn_default_i64 : Djinn_default i64 := djinn_default_scalar I64.
#[global] Instance djinn_default_i128 : Djinn_default i128 := djinn_default_scalar I128.
#[global] Instance djinn_default_isize : Djinn_default isize := djinn_default_scalar Isize.
#[global] Instance djinn_default_u8 : Djinn_default u8 := djinn_default_scalar U8.
#[global] Instance djinn_default_u16 : Djinn_default u16 := djinn_default_scalar U16.
#[global] Instance djinn_default_u32 : Djinn_default u32 := djinn_default_scalar U32.
#[global] Instance djinn_default_u64 : Djinn_default u64 := djinn_default_scalar U64.
#[global] Instance djinn_default_u128 : Djinn_default u128 := djinn_default_scalar U128.
#[global] Instance djinn_default_usize : Djinn_default usize := djinn_default_scalar Usize.
#[global] Instance djinn_default_bool : Djinn_default bool := false.
#[global] Instance djinn_default_Z : Djinn_default Z := 0.
#[global] Instance djinn_default_nat : Djinn_default nat := O.
#[global] Instance djinn_default_unit : Djinn_default unit := tt.
#[global] Instance djinn_default_list {T} : Djinn_default (list T) := [].
#[global] Instance djinn_default_fun {A B} `{Djinn_default B} : Djinn_default (A -> B) := fun _ => djinn_default.
#[global] Instance djinn_default_option {T} : Djinn_default (option T) := None.
#[global] Instance djinn_default_prod {A B} `{Djinn_default A} `{Djinn_default B} : Djinn_default (A * B) :=
  (djinn_default, djinn_default).
#[global] Instance djinn_default_slice {T} : Djinn_default (slice T) := exist _ [] le_0_usize_max.
#[global] Instance djinn_default_vec {T} : Djinn_default (alloc_vec_Vec T) := alloc_vec_Vec_new T.
#[global] Instance djinn_default_array {T} `{Djinn_default T} (n : usize) : Djinn_default (array T n) :=
  array_repeat n djinn_default.

(** * Sequences *)

(** * Total maps (`TotalMap<K, V>`: functions) *)

(** `m.set(k, v)` *)
Definition djinn_upd {K V} (m : K -> V) (k : K) (v : V) : K -> V :=
  fun x => if djinn_decide (x = k) then v else m x.

Lemma djinn_upd_same {K V} (m : K -> V) k v : djinn_upd m k v k = v.
Proof. unfold djinn_upd; rewrite djinn_decide_true; reflexivity. Qed.

Lemma djinn_upd_other {K V} (m : K -> V) k v x : x <> k -> djinn_upd m k v x = m x.
Proof. intros H; unfold djinn_upd; rewrite djinn_decide_false; auto. Qed.

Definition djinn_at {T} `{Djinn_default T} (l : list T) (i : Z) : T :=
  List.nth (Z.to_nat i) l djinn_default.

Definition djinn_range {T} (l : list T) (a b : Z) : list T :=
  List.firstn (Z.to_nat (b - a)) (List.skipn (Z.to_nat a) l).

Definition djinn_sum (l : list Z) : Z := List.fold_right Z.add 0 l.

Definition djinn_count {T} (p : T -> Prop) (l : list T) : Z :=
  Z.of_nat (List.length (List.filter (fun x => djinn_decide (p x)) l)).

(** `lo, lo + 1, …, hi - 1` *)
Definition djinn_zrange (lo hi : Z) : list Z :=
  List.map (fun k => lo + Z.of_nat k) (List.seq 0 (Z.to_nat (hi - lo))).

(** `R` holds of every two adjacent elements (`windows(2).all`). *)
Fixpoint djinn_chain {T} (R : T -> T -> Prop) (l : list T) : Prop :=
  match l with
  | x :: ((y :: _) as t) => R x y /\ djinn_chain R t
  | _ => True
  end.

Definition djinn_last {T} (l : list T) : option T := List.hd_error (List.rev l).

Definition djinn_is_some {T} (o : option T) : bool :=
  match o with Some _ => true | None => false end.

Definition djinn_unwrap {T} `{Djinn_default T} (o : option T) : T :=
  match o with Some x => x | None => djinn_default end.

(** * Integers *)

(** Euclidean division: `a = b * djinn_div a b + djinn_mod a b` and
    `0 <= djinn_mod a b < |b|` for `b <> 0`. *)
Definition djinn_div (a b : Z) : Z := Z.sgn b * (a / Z.abs b).
Definition djinn_mod (a b : Z) : Z := a mod Z.abs b.

(** The residue of `x` modulo `m` in `[-m/2, m/2)`: two's complement wrapping. *)
Definition djinn_bmod (x m : Z) : Z :=
  let r := x mod m in if r <? (m + 1) / 2 then r else r - m.

Lemma djinn_div_mod (a b : Z) : b <> 0 -> a = b * djinn_div a b + djinn_mod a b /\ 0 <= djinn_mod a b < Z.abs b.
Proof.
  intros Hb; unfold djinn_div, djinn_mod.
  assert (Ha : 0 < Z.abs b) by lia.
  pose proof (Z.div_mod a (Z.abs b) ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound a (Z.abs b) Ha) as B.
  split; [|exact B].
  destruct (Z.abs_spec b) as [[Hp Habs] | [Hn Habs]]; rewrite Habs in *.
  - rewrite Z.sgn_pos by lia; lia.
  - rewrite Z.sgn_neg by lia; lia.
Qed.

(** * Bridging the Aeneas model *)

Lemma scalar_ext {ty} (a b : scalar ty) : to_Z a = to_Z b -> a = b.
Proof.
  destruct a as [a Ha], b as [b Hb]; unfold to_Z; simpl; intros ->.
  f_equal; apply proof_irrelevance.
Qed.

Lemma to_Z_bounds {ty} (a : scalar ty) : scalar_min ty <= to_Z a <= scalar_max ty.
Proof. exact (proj2_sig a). Qed.

Lemma in_bounds_true ty z : scalar_min ty <= z <= scalar_max ty -> scalar_in_bounds ty z = true.
Proof.
  intros [H1 H2]; unfold scalar_in_bounds, scalar_ge_min, scalar_le_max.
  apply andb_true_intro; split; apply orb_true_intro; right; apply Z.leb_le; lia.
Qed.

Lemma mk_scalar_ok ty z : scalar_min ty <= z <= scalar_max ty ->
  exists r, mk_scalar ty z = Ok r /\ to_Z r = z.
Proof.
  intros H; unfold mk_scalar.
  destruct (sumbool_of_bool (scalar_in_bounds ty z)) as [E|E].
  - eexists; split; reflexivity.
  - rewrite in_bounds_true in E by exact H; discriminate.
Qed.

Lemma scalar_add_ok {ty} (a b : scalar ty) : scalar_min ty <= to_Z a + to_Z b <= scalar_max ty ->
  exists r, scalar_add a b = Ok r /\ to_Z r = to_Z a + to_Z b.
Proof. apply mk_scalar_ok. Qed.

Lemma scalar_sub_ok {ty} (a b : scalar ty) : scalar_min ty <= to_Z a - to_Z b <= scalar_max ty ->
  exists r, scalar_sub a b = Ok r /\ to_Z r = to_Z a - to_Z b.
Proof. apply mk_scalar_ok. Qed.

Lemma scalar_mul_ok {ty} (a b : scalar ty) : scalar_min ty <= to_Z a * to_Z b <= scalar_max ty ->
  exists r, scalar_mul a b = Ok r /\ to_Z r = to_Z a * to_Z b.
Proof. apply mk_scalar_ok. Qed.

Lemma usize_add_ok (a b : usize) : to_Z a + to_Z b <= usize_max ->
  exists r, usize_add a b = Ok r /\ to_Z r = to_Z a + to_Z b.
Proof.
  intros H; apply mk_scalar_ok.
  pose proof (to_Z_bounds a); pose proof (to_Z_bounds b).
  simpl in *; unfold usize_min in *; lia.
Qed.

Lemma ltb_spec {ty} (a b : scalar ty) : scalar_ltb a b = (to_Z a <? to_Z b).
Proof. reflexivity. Qed.
Lemma gtb_spec {ty} (a b : scalar ty) : scalar_gtb a b = (to_Z a >? to_Z b).
Proof. reflexivity. Qed.
Lemma leb_spec {ty} (a b : scalar ty) : scalar_leb a b = (to_Z a <=? to_Z b).
Proof. reflexivity. Qed.
Lemma geb_spec {ty} (a b : scalar ty) : scalar_geb a b = (to_Z a >=? to_Z b).
Proof. reflexivity. Qed.
Lemma eqb_spec {ty} (a b : scalar ty) : scalar_eqb a b = (to_Z a =? to_Z b).
Proof. reflexivity. Qed.

Lemma slice_len_spec {T} (v : slice T) : to_Z (slice_len v) = Z.of_nat (length (slice_to_list v)).
Proof. reflexivity. Qed.

Lemma slice_len_bound {T} (v : slice T) : Z.of_nat (length (slice_to_list v)) <= usize_max.
Proof. exact (proj2_sig v). Qed.

(** The comparisons of the hypotheses, as comparisons of `Z`s (for `lia`). *)
Ltac zify_cmp :=
  repeat match goal with
  | H : context [scalar_ltb ?a ?b] |- _ => rewrite ltb_spec in H
  | H : context [scalar_gtb ?a ?b] |- _ => rewrite gtb_spec in H
  | H : context [scalar_leb ?a ?b] |- _ => rewrite leb_spec in H
  | H : context [scalar_geb ?a ?b] |- _ => rewrite geb_spec in H
  | H : context [scalar_eqb ?a ?b] |- _ => rewrite eqb_spec in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H
  | H : (_ >=? _) = true |- _ => rewrite Z.geb_leb in H
  | H : (_ >=? _) = false |- _ => rewrite Z.geb_leb in H
  | H : djinn_decide _ = true |- _ => apply djinn_decide_spec in H
  | H : djinn_decide _ = false |- _ => apply djinn_decide_false_iff in H
  end.
