(** Primitives.v — rust-djinn's model of the Rust primitives for the Rocq
    backend. TRUSTED: it asserts that the Rust operations behave like the
    definitions below.

    Derived from Aeneas's [backends/coq/Primitives.v]. Every [Axiom] of the
    original is replaced by a definition, so that the models are definitions
    and an obligation's [Print Assumptions] names nothing of this file:
    - [isize]/[usize] are 64-bit (the Lean backend's [platform_64]);
    - slices, arrays and [Vec]s are lists, indexed with [nth_error];
    - [mk_array] checks the literal's length by computation (the original
      axiom [mk_array : forall T n l, array T n] proves [False] at an empty
      [T]);
    - [&], [|], [^], [!], [<<], [>>] are defined, a shift by [bits] or more
      fails (Rust panics);
    - [/] truncates toward zero ([Z.quot], as Rust does; the original used
      [Z.div]), [%] fails on a zero divisor and wherever [/] overflows (the
      original returned [Ok x] for [x % 0]);
    - [as] between integers wraps (Rust's semantics), it never fails;
    - the [MIN]/[MAX] constants have their own types and values (the
      original typed [U8_MIN] as [u32] and set [U128_MAX] to [u64::MAX]). *)
Require Import Lia.
Require Coq.Strings.Ascii.
Require Coq.Strings.String.
Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znat.
Require Import List.
Import ListNotations.

Module Primitives.

  (* TODO: use more *)
Declare Scope Primitives_scope.

(*** Result *)

Inductive error :=
  | Failure
  | OutOfFuel.

Inductive result A :=
  | Ok : A -> result A
  | Fail_ : error -> result A.

Arguments Ok {_} a.
Arguments Fail_ {_}.

Definition bind {A B} (m: result A) (f: A -> result B) : result B :=
  match m with
  | Fail_ e => Fail_ e
  | Ok x => f x
  end.

Definition return_ {A: Type} (x: A) : result A := Ok x.
Definition fail_ {A: Type} (e: error) : result A := Fail_ e.

Notation "x <- c1 ; c2" := (bind c1 (fun x => c2))
  (at level 61, c1 at next level, right associativity).

(** Monadic assert *)
Definition massert (b: bool) : result unit :=
  if b then Ok tt else Fail_ Failure.

(** Normalize and unwrap a successful result (used for globals) *)
Definition eval_result_refl {A} {x} (a: result A) (p: a = Ok x) : A :=
  match a as r return (r = Ok x -> A) with
  | Ok a' => fun _  => a'
  | Fail_ e   => fun p' =>
      False_rect _ (eq_ind (Fail_ e)
          (fun e : result A =>
          match e with
          | Ok _ => False
          | Fail_ e => True
          end)
        I (Ok x) p')
  end p.

Notation "x %global" := (eval_result_refl x eq_refl) (at level 40).
Notation "x %return" := (eval_result_refl x eq_refl) (at level 40).

(* Sanity check *)

(*** Misc *)

Definition string := Coq.Strings.String.string.
Definition str := string.
Inductive Never : Type :=.
Definition char := Coq.Strings.Ascii.ascii.
Definition char_of_byte := Coq.Strings.Ascii.ascii_of_byte.

Definition core_mem_replace {a : Type} (x : a) (y : a) : a * a := (x, x) .

Definition bool_and (a b : bool) : bool := andb a b.
Definition bool_or (a b : bool) : bool := orb a b.
Definition bool_xor (a b : bool) : bool := xorb a b.

Record mut_raw_ptr (T : Type) := { mut_raw_ptr_v : T }.
Record const_raw_ptr (T : Type) := { const_raw_ptr_v : T }.

(*** Scalars *)

Definition i8_min   : Z := -128%Z.
Definition i8_max   : Z := 127%Z.
Definition i16_min  : Z := -32768%Z.
Definition i16_max  : Z := 32767%Z.
Definition i32_min  : Z := -2147483648%Z.
Definition i32_max  : Z := 2147483647%Z.
Definition i64_min  : Z := -9223372036854775808%Z.
Definition i64_max  : Z := 9223372036854775807%Z.
Definition i128_min : Z := -170141183460469231731687303715884105728%Z.
Definition i128_max : Z := 170141183460469231731687303715884105727%Z.
Definition u8_min   : Z := 0%Z.
Definition u8_max   : Z := 255%Z.
Definition u16_min  : Z := 0%Z.
Definition u16_max  : Z := 65535%Z.
Definition u32_min  : Z := 0%Z.
Definition u32_max  : Z := 4294967295%Z.
Definition u64_min  : Z := 0%Z.
Definition u64_max  : Z := 18446744073709551615%Z.
Definition u128_min : Z := 0%Z.
Definition u128_max : Z := 340282366920938463463374607431768211455%Z.

(** The bounds of [isize] and [usize] vary with the architecture. *)
Definition isize_min : Z := i64_min.
Definition isize_max : Z := i64_max.
Definition usize_min : Z := 0%Z.
Definition usize_max : Z := u64_max.

Open Scope Z_scope.
Open Scope bool_scope.

(** We provide those lemmas to reason about the bounds of [isize] and [usize] *)
Lemma isize_min_bound : isize_min <= i32_min.
Proof. unfold isize_min, i64_min, i32_min; lia. Qed.
Lemma isize_max_bound : i32_max <= isize_max.
Proof. unfold isize_max, i64_max, i32_max; lia. Qed.
Lemma usize_max_bound : u32_max <= usize_max.
Proof. unfold usize_max, u64_max, u32_max; lia. Qed.

Inductive scalar_ty :=
  | Isize
  | I8
  | I16
  | I32
  | I64
  | I128
  | Usize
  | U8
  | U16
  | U32
  | U64
  | U128
.

Definition scalar_min (ty: scalar_ty) : Z :=
  match ty with
  | Isize => isize_min
  | I8 => i8_min
  | I16 => i16_min
  | I32 => i32_min
  | I64 => i64_min
  | I128 => i128_min
  | Usize => usize_min
  | U8 => u8_min
  | U16 => u16_min
  | U32 => u32_min
  | U64 => u64_min
  | U128 => u128_min
end.

Definition scalar_max (ty: scalar_ty) : Z :=
  match ty with
  | Isize => isize_max
  | I8 => i8_max
  | I16 => i16_max
  | I32 => i32_max
  | I64 => i64_max
  | I128 => i128_max
  | Usize => usize_max
  | U8 => u8_max
  | U16 => u16_max
  | U32 => u32_max
  | U64 => u64_max
  | U128 => u128_max
end.

(** We use the following conservative bounds to make sure we can compute bound
    checks in most situations *)
Definition scalar_min_cons (ty: scalar_ty) : Z :=
  match ty with
  | Isize => i32_min
  | Usize => u32_min
  | _ => scalar_min ty
end.

Definition scalar_max_cons (ty: scalar_ty) : Z :=
  match ty with
  | Isize => i32_max
  | Usize => u32_max
  | _ => scalar_max ty
end.

Lemma scalar_min_cons_valid : forall ty, scalar_min ty <= scalar_min_cons ty .
Proof.
  destruct ty; unfold scalar_min_cons, scalar_min; try lia.
  - pose isize_min_bound; lia.
  - apply Z.le_refl.
Qed.

Lemma scalar_max_cons_valid : forall ty, scalar_max ty >= scalar_max_cons ty .
Proof.
  destruct ty; unfold scalar_max_cons, scalar_max; try lia.
  - pose isize_max_bound; lia.
  - pose usize_max_bound. lia.
Qed.

Definition scalar (ty: scalar_ty) : Type :=
 { x: Z | scalar_min ty <= x <= scalar_max ty }.

Definition to_Z {ty} (x: scalar ty) : Z := proj1_sig x.

(** Bounds checks: we start by using the conservative bounds, to make sure we
    can compute in most situations, then we use the real bounds (for [isize]
    and [usize]). *)
Definition scalar_ge_min (ty: scalar_ty) (x: Z) : bool :=
  Z.leb (scalar_min_cons ty) x || Z.leb (scalar_min ty) x.

Definition scalar_le_max (ty: scalar_ty) (x: Z) : bool :=
  Z.leb x (scalar_max_cons ty) || Z.leb x (scalar_max ty).

Lemma scalar_ge_min_valid (ty: scalar_ty) (x: Z) :
  scalar_ge_min ty x = true -> scalar_min ty <= x .
Proof.
  unfold scalar_ge_min.
  pose (scalar_min_cons_valid ty).
  lia.
Qed.

Lemma scalar_le_max_valid (ty: scalar_ty) (x: Z) :
  scalar_le_max ty x = true -> x <= scalar_max ty .
Proof.
  unfold scalar_le_max.
  pose (scalar_max_cons_valid ty).
  lia.
Qed.

Definition scalar_in_bounds (ty: scalar_ty) (x: Z) : bool :=
  scalar_ge_min ty x && scalar_le_max ty x .

Lemma scalar_in_bounds_valid (ty: scalar_ty) (x: Z) :
  scalar_in_bounds ty x = true -> scalar_min ty <= x <= scalar_max ty .
Proof.
  unfold scalar_in_bounds.
  intros H.
  destruct (scalar_ge_min ty x) eqn:Hmin.
  - destruct (scalar_le_max ty x) eqn:Hmax.
    + pose (scalar_ge_min_valid ty x Hmin).
      pose (scalar_le_max_valid ty x Hmax).
      lia.
    + inversion H.
  - inversion H.
Qed.

Import Sumbool.

Definition mk_scalar (ty: scalar_ty) (x: Z) : result (scalar ty) :=
  match sumbool_of_bool (scalar_in_bounds ty x) with
  | left H => Ok (exist _ x (scalar_in_bounds_valid _ _ H))
  | right _ => Fail_ Failure
  end.

Definition scalar_add {ty} (x y: scalar ty) : result (scalar ty) := mk_scalar ty (to_Z x + to_Z y).

Definition scalar_sub {ty} (x y: scalar ty) : result (scalar ty) := mk_scalar ty (to_Z x - to_Z y).

Definition scalar_mul {ty} (x y: scalar ty) : result (scalar ty) := mk_scalar ty (to_Z x * to_Z y).

(** Rust's [/] truncates toward zero, and panics on a zero divisor and on
    overflow ([MIN / -1]). *)
Definition scalar_div {ty} (x y: scalar ty) : result (scalar ty) :=
  if to_Z y =? 0 then Fail_ Failure else
  mk_scalar ty (Z.quot (to_Z x) (to_Z y)).

(** Rust's [%] panics wherever [/] does ([x % 0], [MIN % -1]). *)
Definition scalar_rem {ty} (x y: scalar ty) : result (scalar ty) :=
  if to_Z y =? 0 then Fail_ Failure else
  match mk_scalar ty (Z.quot (to_Z x) (to_Z y)) with
  | Fail_ e => Fail_ e
  | Ok _ => mk_scalar ty (Z.rem (to_Z x) (to_Z y))
  end.
  
Definition scalar_neg {ty} (x: scalar ty) : result (scalar ty) := mk_scalar ty (-(to_Z x)).

(** Wrapping into a type's range: the two's complement residue. *)
Definition scalar_modulus (ty : scalar_ty) : Z := scalar_max ty - scalar_min ty + 1.

Definition scalar_bits (ty : scalar_ty) : Z :=
  match ty with
  | I8 | U8 => 8 | I16 | U16 => 16 | I32 | U32 => 32
  | I64 | U64 | Isize | Usize => 64 | I128 | U128 => 128
  end.

Lemma scalar_modulus_pos ty : 0 < scalar_modulus ty.
Proof. destruct ty; vm_compute; reflexivity. Qed.

Definition wrap (ty : scalar_ty) (z : Z) : Z :=
  scalar_min ty + Z.modulo (z - scalar_min ty) (scalar_modulus ty).

Lemma wrap_bounds ty z : scalar_min ty <= wrap ty z <= scalar_max ty.
Proof.
  unfold wrap. pose proof (Z.mod_pos_bound (z - scalar_min ty) _ (scalar_modulus_pos ty)).
  unfold scalar_modulus in *. lia.
Qed.

Definition mk_wrapped (ty : scalar_ty) (z : Z) : scalar ty :=
  exist _ (wrap ty z) (wrap_bounds ty z).

(** On values in range, [&], [|], [^] (of two values of one type) and [!]
    give a value in range: two's complement of the same width. The
    wrapping only supplies the bound's proof (it is the identity there),
    except for [!] on an unsigned value ([Z.lnot x = -x-1], wrapped to
    [MAX - x]). *)
Definition scalar_xor {ty} (x y : scalar ty) : scalar ty := mk_wrapped ty (Z.lxor (to_Z x) (to_Z y)).
Definition scalar_or {ty} (x y : scalar ty) : scalar ty := mk_wrapped ty (Z.lor (to_Z x) (to_Z y)).
Definition scalar_and {ty} (x y : scalar ty) : scalar ty := mk_wrapped ty (Z.land (to_Z x) (to_Z y)).
Definition scalar_not {ty} (x : scalar ty) : scalar ty := mk_wrapped ty (Z.lnot (to_Z x)).

(** [x << k] and [x >> k] panic for [k] outside [0, bits); [<<] drops the
    bits shifted out (wraps), [>>] is arithmetic on a signed [x]. *)
Definition scalar_shl {ty0 ty1} (x : scalar ty0) (k : scalar ty1) : result (scalar ty0) :=
  if (0 <=? to_Z k) && (to_Z k <? scalar_bits ty0)
  then Ok (mk_wrapped ty0 (Z.shiftl (to_Z x) (to_Z k))) else Fail_ Failure.
Definition scalar_shr {ty0 ty1} (x : scalar ty0) (k : scalar ty1) : result (scalar ty0) :=
  if (0 <=? to_Z k) && (to_Z k <? scalar_bits ty0)
  then Ok (mk_wrapped ty0 (Z.shiftr (to_Z x) (to_Z k))) else Fail_ Failure.

(** [x as T] between integer types wraps (truncation, sign extension); it
    never panics. *)
Definition scalar_cast (src_ty tgt_ty : scalar_ty) (x : scalar src_ty) : result (scalar tgt_ty) :=
  Ok (mk_wrapped tgt_ty (to_Z x)).

(* This can't fail, but for now we make all casts faillible (easier for the translation) *)
Definition scalar_cast_bool (tgt_ty : scalar_ty) (x : bool) : result (scalar tgt_ty) :=
  mk_scalar tgt_ty (if x then 1 else 0).

(** Comparisons *)
Definition scalar_leb {ty : scalar_ty} (x : scalar ty) (y : scalar ty) : bool :=
  Z.leb (to_Z x) (to_Z y) .

Definition scalar_ltb {ty : scalar_ty} (x : scalar ty) (y : scalar ty) : bool :=
  Z.ltb (to_Z x) (to_Z y) .

Definition scalar_geb {ty : scalar_ty} (x : scalar ty) (y : scalar ty) : bool :=
  Z.geb (to_Z x) (to_Z y) .

Definition scalar_gtb {ty : scalar_ty} (x : scalar ty) (y : scalar ty) : bool :=
  Z.gtb (to_Z x) (to_Z y) .

Definition scalar_eqb {ty : scalar_ty} (x : scalar ty) (y : scalar ty) : bool :=
  Z.eqb (to_Z x) (to_Z y) .

Definition scalar_neqb {ty : scalar_ty} (x : scalar ty) (y : scalar ty) : bool :=
  negb (Z.eqb (to_Z x) (to_Z y)) .

(** The scalar types *)
Definition isize := scalar Isize.
Definition i8    := scalar I8.
Definition i16   := scalar I16.
Definition i32   := scalar I32.
Definition i64   := scalar I64.
Definition i128  := scalar I128.
Definition usize := scalar Usize.
Definition u8    := scalar U8.
Definition u16   := scalar U16.
Definition u32   := scalar U32.
Definition u64   := scalar U64.
Definition u128  := scalar U128.

(** Negaion *)
Definition isize_neg := @scalar_neg Isize.
Definition i8_neg    := @scalar_neg I8.
Definition i16_neg   := @scalar_neg I16.
Definition i32_neg   := @scalar_neg I32.
Definition i64_neg   := @scalar_neg I64.
Definition i128_neg  := @scalar_neg I128.

(** Division *)
Definition isize_div := @scalar_div Isize.
Definition i8_div    := @scalar_div I8.
Definition i16_div   := @scalar_div I16.
Definition i32_div   := @scalar_div I32.
Definition i64_div   := @scalar_div I64.
Definition i128_div  := @scalar_div I128.
Definition usize_div := @scalar_div Usize.
Definition u8_div    := @scalar_div U8.
Definition u16_div   := @scalar_div U16.
Definition u32_div   := @scalar_div U32.
Definition u64_div   := @scalar_div U64.
Definition u128_div  := @scalar_div U128.

(** Remainder *)
Definition isize_rem := @scalar_rem Isize.
Definition i8_rem    := @scalar_rem I8.
Definition i16_rem   := @scalar_rem I16.
Definition i32_rem   := @scalar_rem I32.
Definition i64_rem   := @scalar_rem I64.
Definition i128_rem  := @scalar_rem I128.
Definition usize_rem := @scalar_rem Usize.
Definition u8_rem    := @scalar_rem U8.
Definition u16_rem   := @scalar_rem U16.
Definition u32_rem   := @scalar_rem U32.
Definition u64_rem   := @scalar_rem U64.
Definition u128_rem  := @scalar_rem U128.

(** Addition *)
Definition isize_add := @scalar_add Isize.
Definition i8_add    := @scalar_add I8.
Definition i16_add   := @scalar_add I16.
Definition i32_add   := @scalar_add I32.
Definition i64_add   := @scalar_add I64.
Definition i128_add  := @scalar_add I128.
Definition usize_add := @scalar_add Usize.
Definition u8_add    := @scalar_add U8.
Definition u16_add   := @scalar_add U16.
Definition u32_add   := @scalar_add U32.
Definition u64_add   := @scalar_add U64.
Definition u128_add  := @scalar_add U128.

(** Substraction *)
Definition isize_sub := @scalar_sub Isize.
Definition i8_sub    := @scalar_sub I8.
Definition i16_sub   := @scalar_sub I16.
Definition i32_sub   := @scalar_sub I32.
Definition i64_sub   := @scalar_sub I64.
Definition i128_sub  := @scalar_sub I128.
Definition usize_sub := @scalar_sub Usize.
Definition u8_sub    := @scalar_sub U8.
Definition u16_sub   := @scalar_sub U16.
Definition u32_sub   := @scalar_sub U32.
Definition u64_sub   := @scalar_sub U64.
Definition u128_sub  := @scalar_sub U128.

(** Multiplication *)
Definition isize_mul := @scalar_mul Isize.
Definition i8_mul    := @scalar_mul I8.
Definition i16_mul   := @scalar_mul I16.
Definition i32_mul   := @scalar_mul I32.
Definition i64_mul   := @scalar_mul I64.
Definition i128_mul  := @scalar_mul I128.
Definition usize_mul := @scalar_mul Usize.
Definition u8_mul    := @scalar_mul U8.
Definition u16_mul   := @scalar_mul U16.
Definition u32_mul   := @scalar_mul U32.
Definition u64_mul   := @scalar_mul U64.
Definition u128_mul  := @scalar_mul U128.

(** Xor *)
Definition u8_xor := @scalar_xor U8.
Definition u16_xor := @scalar_xor U16.
Definition u32_xor := @scalar_xor U32.
Definition u64_xor := @scalar_xor U64.
Definition u128_xor := @scalar_xor U128.
Definition usize_xor := @scalar_xor Usize.
Definition i8_xor := @scalar_xor I8.
Definition i16_xor := @scalar_xor I16.
Definition i32_xor := @scalar_xor I32.
Definition i64_xor := @scalar_xor I64.
Definition i128_xor := @scalar_xor I128.
Definition isize_xor := @scalar_xor Isize.

(** Or *)
Definition u8_or := @scalar_or U8.
Definition u16_or := @scalar_or U16.
Definition u32_or := @scalar_or U32.
Definition u64_or := @scalar_or U64.
Definition u128_or := @scalar_or U128.
Definition usize_or := @scalar_or Usize.
Definition i8_or := @scalar_or I8.
Definition i16_or := @scalar_or I16.
Definition i32_or := @scalar_or I32.
Definition i64_or := @scalar_or I64.
Definition i128_or := @scalar_or I128.
Definition isize_or := @scalar_or Isize.

(** And *)
Definition u8_and := @scalar_and U8.
Definition u16_and := @scalar_and U16.
Definition u32_and := @scalar_and U32.
Definition u64_and := @scalar_and U64.
Definition u128_and := @scalar_and U128.
Definition usize_and := @scalar_and Usize.
Definition i8_and := @scalar_and I8.
Definition i16_and := @scalar_and I16.
Definition i32_and := @scalar_and I32.
Definition i64_and := @scalar_and I64.
Definition i128_and := @scalar_and I128.
Definition isize_and := @scalar_and Isize.

(** Shift left *)
Definition u8_shl {ty} := @scalar_shl U8 ty.
Definition u16_shl {ty} := @scalar_shl U16 ty.
Definition u32_shl {ty} := @scalar_shl U32 ty.
Definition u64_shl {ty} := @scalar_shl U64 ty.
Definition u128_shl {ty} := @scalar_shl U128 ty.
Definition usize_shl {ty} := @scalar_shl Usize ty.
Definition i8_shl {ty} := @scalar_shl I8 ty.
Definition i16_shl {ty} := @scalar_shl I16 ty.
Definition i32_shl {ty} := @scalar_shl I32 ty.
Definition i64_shl {ty} := @scalar_shl I64 ty.
Definition i128_shl {ty} := @scalar_shl I128 ty.
Definition isize_shl {ty} := @scalar_shl Isize ty.

(** Shift right *)
Definition u8_shr {ty} := @scalar_shr U8 ty.
Definition u16_shr {ty} := @scalar_shr U16 ty.
Definition u32_shr {ty} := @scalar_shr U32 ty.
Definition u64_shr {ty} := @scalar_shr U64 ty.
Definition u128_shr {ty} := @scalar_shr U128 ty.
Definition usize_shr {ty} := @scalar_shr Usize ty.
Definition i8_shr {ty} := @scalar_shr I8 ty.
Definition i16_shr {ty} := @scalar_shr I16 ty.
Definition i32_shr {ty} := @scalar_shr I32 ty.
Definition i64_shr {ty} := @scalar_shr I64 ty.
Definition i128_shr {ty} := @scalar_shr I128 ty.
Definition isize_shr {ty} := @scalar_shr Isize ty.

(** Not *)
Definition u8_not := @scalar_not U8.
Definition u16_not := @scalar_not U16.
Definition u32_not := @scalar_not U32.
Definition u64_not := @scalar_not U64.
Definition u128_not := @scalar_not U128.
Definition usize_not := @scalar_not Usize.
Definition i8_not := @scalar_not I8.
Definition i16_not := @scalar_not I16.
Definition i32_not := @scalar_not I32.
Definition i64_not := @scalar_not I64.
Definition i128_not := @scalar_not I128.
Definition isize_not := @scalar_not Isize.

(** Small utility *)
Definition usize_to_nat (x: usize) : nat := Z.to_nat (to_Z x).

(** Notations *)
Notation "x %isize" := ((mk_scalar Isize x)%return) (at level 9).
Notation "x %i8"    := ((mk_scalar I8    x)%return) (at level 9).
Notation "x %i16"   := ((mk_scalar I16   x)%return) (at level 9).
Notation "x %i32"   := ((mk_scalar I32   x)%return) (at level 9).
Notation "x %i64"   := ((mk_scalar I64   x)%return) (at level 9).
Notation "x %i128"  := ((mk_scalar I128  x)%return) (at level 9).
Notation "x %usize" := ((mk_scalar Usize x)%return) (at level 9).
Notation "x %u8"    := ((mk_scalar U8    x)%return) (at level 9).
Notation "x %u16"   := ((mk_scalar U16   x)%return) (at level 9).
Notation "x %u32"   := ((mk_scalar U32   x)%return) (at level 9).
Notation "x %u64"   := ((mk_scalar U64   x)%return) (at level 9).
Notation "x %u128"  := ((mk_scalar U128  x)%return) (at level 9).

Notation "x s= y" := (scalar_eqb x y)  (at level 80) : Primitives_scope.
Notation "x s<> y" := (scalar_neqb x y) (at level 80) : Primitives_scope.
Notation "x s<= y" := (scalar_leb x y)  (at level 80) : Primitives_scope.
Notation "x s< y" := (scalar_ltb x y)  (at level 80) : Primitives_scope.
Notation "x s>= y" := (scalar_geb x y)  (at level 80) : Primitives_scope.
Notation "x s> y" := (scalar_gtb x y)  (at level 80) : Primitives_scope.

(** Constants *)
Definition core_num_U8_MIN    := u8_min %u8.
Definition core_num_U16_MIN   := u16_min %u16.
Definition core_num_U32_MIN   := u32_min %u32.
Definition core_num_U64_MIN   := u64_min %u64.
Definition core_num_U128_MIN  := u128_min %u128.
Definition core_num_Usize_MIN := usize_min %usize.
Definition core_num_I8_MIN    := i8_min %i8.
Definition core_num_I16_MIN   := i16_min %i16.
Definition core_num_I32_MIN   := i32_min %i32.
Definition core_num_I64_MIN   := i64_min %i64.
Definition core_num_I128_MIN  := i128_min %i128.
Definition core_num_Isize_MIN := isize_min %isize.

Definition core_num_U8_MAX    := u8_max %u8.
Definition core_num_U16_MAX   := u16_max %u16.
Definition core_num_U32_MAX   := u32_max %u32.
Definition core_num_U64_MAX   := u64_max %u64.
Definition core_num_U128_MAX  := u128_max %u128.
Definition core_num_Usize_MAX := usize_max %usize.
Definition core_num_I8_MAX    := i8_max %i8.
Definition core_num_I16_MAX   := i16_max %i16.
Definition core_num_I32_MAX   := i32_max %i32.
Definition core_num_I64_MAX   := i64_max %i64.
Definition core_num_I128_MAX  := i128_max %i128.
Definition core_num_Isize_MAX := isize_max %isize.

(*** core *)

(** Trait declaration: [core::clone::Clone] *)
Record core_clone_Clone (self : Type) := {
  core_clone_Clone_clone : self -> result self;
  core_clone_Clone_clone_from : self -> self -> result self
}.

Definition core_clone_impls_CloneUsize_clone (x : usize) : usize := x.
Definition core_clone_impls_CloneU8_clone (x : u8) : u8 := x.
Definition core_clone_impls_CloneU16_clone (x : u16) : u16 := x.
Definition core_clone_impls_CloneU32_clone (x : u32) : u32 := x.
Definition core_clone_impls_CloneU64_clone (x : u64) : u64 := x.
Definition core_clone_impls_CloneU128_clone (x : u128) : u128 := x.

Definition core_clone_impls_CloneIsize_clone (x : isize) : isize := x.
Definition core_clone_impls_CloneI8_clone (x : i8) : i8 := x.
Definition core_clone_impls_CloneI16_clone (x : i16) : i16 := x.
Definition core_clone_impls_CloneI32_clone (x : i32) : i32 := x.
Definition core_clone_impls_CloneI64_clone (x : i64) : i64 := x.
Definition core_clone_impls_CloneI128_clone (x : i128) : i128 := x.

Definition core_clone_impls_CloneUsize_clone_from (_ x : usize) : usize := x.
Definition core_clone_impls_CloneU8_clone_from (_ x : u8) : u8 := x.
Definition core_clone_impls_CloneU16_clone_from (_ x : u16) : u16 := x.
Definition core_clone_impls_CloneU32_clone_from (_ x : u32) : u32 := x.
Definition core_clone_impls_CloneU64_clone_from (_ x : u64) : u64 := x.
Definition core_clone_impls_CloneU128_clone_from (_ x : u128) : u128 := x.

Definition core_clone_impls_CloneIsize_clone_from (_ x : isize) : isize := x.
Definition core_clone_impls_CloneI8_clone_from (_ x : i8) : i8 := x.
Definition core_clone_impls_CloneI16_clone_from (_ x : i16) : i16 := x.
Definition core_clone_impls_CloneI32_clone_from (_ x : i32) : i32 := x.
Definition core_clone_impls_CloneI64_clone_from (_ x : i64) : i64 := x.
Definition core_clone_impls_CloneI128_clone_from (_ x : i128) : i128 := x.

Definition core_clone_CloneUsize : core_clone_Clone usize := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneUsize_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneU8 : core_clone_Clone u8 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneU8_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneU16 : core_clone_Clone u16 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneU16_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneU32 : core_clone_Clone u32 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneU32_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneU64 : core_clone_Clone u64 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneU64_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneU128 : core_clone_Clone u128 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneU128_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneIsize : core_clone_Clone isize := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneIsize_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneI8 : core_clone_Clone i8 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneI8_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneI16 : core_clone_Clone i16 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneI16_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneI32 : core_clone_Clone i32 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneI32_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneI64 : core_clone_Clone i64 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneI64_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_CloneI128 : core_clone_Clone i128 := {|
  core_clone_Clone_clone := fun x => Ok (core_clone_impls_CloneI128_clone x);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Definition core_clone_impls_CloneBool_clone (b : bool) : bool := b.

Definition core_clone_CloneBool : core_clone_Clone bool := {|
  core_clone_Clone_clone := fun b => Ok (core_clone_impls_CloneBool_clone b);
  core_clone_Clone_clone_from := fun _ y => Ok y
|}.

Record core_marker_Copy (Self : Type) := mkcore_marker_Copy {
  cloneInst : core_clone_Clone Self;
}.

Arguments mkcore_marker_Copy { _ }.
Arguments cloneInst { _ } _.

Definition core_marker_CopyU8 : core_marker_Copy u8 := {|
  cloneInst := core_clone_CloneU8;
|}.

Definition core_marker_CopyU16 : core_marker_Copy u16 := {|
  cloneInst := core_clone_CloneU16;
|}.

Definition core_marker_CopyU32 : core_marker_Copy u32 := {|
  cloneInst := core_clone_CloneU32;
|}.

Definition core_marker_CopyU64 : core_marker_Copy u64 := {|
  cloneInst := core_clone_CloneU64;
|}.

Definition core_marker_CopyU128 : core_marker_Copy u128 := {|
  cloneInst := core_clone_CloneU128;
|}.

Definition core_marker_CopyUsize : core_marker_Copy usize := {|
  cloneInst := core_clone_CloneUsize;
|}.

Definition core_marker_CopyI8 : core_marker_Copy i8 := {|
  cloneInst := core_clone_CloneI8;
|}.

Definition core_marker_CopyI16 : core_marker_Copy i16 := {|
  cloneInst := core_clone_CloneI16;
|}.

Definition core_marker_CopyI32 : core_marker_Copy i32 := {|
  cloneInst := core_clone_CloneI32;
|}.

Definition core_marker_CopyI64 : core_marker_Copy i64 := {|
  cloneInst := core_clone_CloneI64;
|}.

Definition core_marker_CopyI128 : core_marker_Copy i128 := {|
  cloneInst := core_clone_CloneI128;
|}.

Definition core_marker_CopyIsize : core_marker_Copy isize := {|
  cloneInst := core_clone_CloneIsize;
|}.

(** [core::option::{core::option::Option<T>}::unwrap] *)
Definition core_option_Option_unwrap {T : Type} (x : option T) : result T :=
  match x with
  | None => Fail_ Failure
  | Some x => Ok x
  end.

(*** core::ops *)

(* Trait declaration: [core::ops::index::Index] *)
Record core_ops_index_Index (Self Idx Output : Type) := mk_core_ops_index_Index {
  core_ops_index_Index_index : Self -> Idx -> result Output;
}.
Arguments mk_core_ops_index_Index {_ _}.
Arguments core_ops_index_Index_index {_ _}.

(* Trait declaration: [core::ops::index::IndexMut] *)
Record core_ops_index_IndexMut (Self Idx Output : Type) := mk_core_ops_index_IndexMut {
  core_ops_index_IndexMut_indexInst : core_ops_index_Index Self Idx Output;
  core_ops_index_IndexMut_index_mut :
    Self ->
    Idx ->
    result (Output * (Output -> Self));
}.
Arguments mk_core_ops_index_IndexMut {_ _ _}.
Arguments core_ops_index_IndexMut_indexInst {_ _ _}.
Arguments core_ops_index_IndexMut_index_mut {_ _ _}.

(* Trait declaration [core::ops::deref::Deref] *)
Record core_ops_deref_Deref (Self Target : Type) := mk_core_ops_deref_Deref {
  core_ops_deref_Deref_deref : Self -> result Target;
}.
Arguments mk_core_ops_deref_Deref {_}.
Arguments core_ops_deref_Deref_deref {_}.

(* Trait declaration [core::ops::deref::DerefMut] *)
Record core_ops_deref_DerefMut (Self Target : Type) := mk_core_ops_deref_DerefMut {
  core_ops_deref_DerefMut_derefInst : core_ops_deref_Deref Self Target;
  core_ops_deref_DerefMut_deref_mut :
    Self ->
    result (Target * (Target -> Self));
}.
Arguments mk_core_ops_deref_DerefMut {_}.
Arguments core_ops_deref_DerefMut_derefInst {_}.
Arguments core_ops_deref_DerefMut_deref_mut {_}.

Record core_ops_range_Range (T : Type) := mk_core_ops_range_Range {
  core_ops_range_Range_start : T;
  core_ops_range_Range_end_ : T;
}.
Arguments mk_core_ops_range_Range {_}.
Arguments core_ops_range_Range_start {_}.
Arguments core_ops_range_Range_end_ {_}.

(*** [alloc] *)

Definition alloc_boxed_Box_deref {T : Type} (x : T) : T := x.
Definition alloc_boxed_Box_deref_mut {T : Type} (x : T) : T * (T -> T) :=
  (x, fun x => x).

(* Trait instance *)
Definition alloc_boxed_Box_coreopsDerefInst (Self : Type) : core_ops_deref_Deref Self Self := {|
  core_ops_deref_Deref_deref := fun x => Ok (alloc_boxed_Box_deref x);
|}.

(* Trait instance *)
Definition alloc_boxed_Box_coreopsDerefMutInst (Self : Type) : core_ops_deref_DerefMut Self Self := {|
  core_ops_deref_DerefMut_derefInst := alloc_boxed_Box_coreopsDerefInst Self;
  core_ops_deref_DerefMut_deref_mut := fun x => Ok (alloc_boxed_Box_deref_mut x);
|}.


(*** Arrays *)
Definition array T (n : usize) := { l: list T | Z.of_nat (length l) = to_Z n}.

Lemma le_0_usize_max : 0 <= usize_max.
Proof.
  pose (H := usize_max_bound).
  unfold u32_max in H.
  lia.
Qed.

Lemma eqb_imp_eq (x y : Z) : Z.eqb x y = true -> x = y.
Proof.
  lia.
Qed.

(** Replacing the element at [n] (the list unchanged past its end). *)
Fixpoint djinn_list_update {A} (l: list A) (n: nat) (a: A) : list A :=
  match l with
  | [] => []
  | x :: t => match n with 0%nat => a :: t | S m => x :: djinn_list_update t m a end
  end.

Lemma djinn_list_update_length {A} (l: list A) n a : length (djinn_list_update l n a) = length l.
Proof. revert n; induction l; intros [|n]; simpl; auto. Qed.

(** An array literal: Aeneas writes [mk_array N [x1; ...; xN]], and the
    length is checked by computation when the literal is elaborated (the
    instance below). *)
Class ArrayLen {T : Type} (n : usize) (l : list T) : Prop :=
  array_len_ok : Z.of_nat (length l) = to_Z n.
#[global] Hint Extern 1 (@ArrayLen _ _ _) => (unfold ArrayLen; vm_compute; reflexivity) : typeclass_instances.

Definition mk_array {T : Type} (n : usize) (l : list T) `{H : @ArrayLen T n l} : array T n :=
  exist _ l H.

Lemma array_repeat_length {T : Type} (n : usize) (x : T) :
  Z.of_nat (length (repeat x (Z.to_nat (to_Z n)))) = to_Z n.
Proof. rewrite repeat_length. pose proof (proj2_sig n) as H. unfold to_Z, scalar_min, usize_min in *. lia. Qed.

(* For initialization *)
Definition array_repeat {T : Type} (n : usize) (x : T) : array T n :=
  exist _ (repeat x (Z.to_nat (to_Z n))) (array_repeat_length n x).

Definition array_to_list {T : Type} {n : usize} (a : array T n) : list T := proj1_sig a.

Definition array_index_usize {T : Type} {n : usize} (a : array T n) (i : usize) : result T :=
  match nth_error (proj1_sig a) (Z.to_nat (to_Z i)) with
  | Some x => Ok x
  | None => Fail_ Failure
  end.

Definition array_update {T : Type} {n : usize} (a : array T n) (i : usize) (nx : T) : array T n :=
  exist _ (djinn_list_update (proj1_sig a) (Z.to_nat (to_Z i)) nx)
    (eq_ind_r (fun k => Z.of_nat k = to_Z n) (proj2_sig a) (djinn_list_update_length _ _ _)).

Definition array_update_usize {T : Type} {n : usize} (a : array T n) (i : usize) (nx : T) : result (array T n) :=
  if Z.ltb (to_Z i) (to_Z n) then Ok (array_update a i nx) else Fail_ Failure.

Definition array_index_mut_usize {T : Type} {n : usize} (a : array T n) (i : usize) :
  result (T * (T -> array T n)) :=
  match array_index_usize a i with
  | Fail_ e => Fail_ e
  | Ok x => Ok (x, array_update a i)
  end.

(*** Slice *)
Definition slice T := { l: list T | Z.of_nat (length l) <= usize_max}.

Definition slice_to_list {T : Type} (s : slice T) : list T := proj1_sig s.

Lemma slice_len_bounds {T : Type} (s : slice T) :
  scalar_min Usize <= Z.of_nat (length (proj1_sig s)) <= scalar_max Usize.
Proof. pose proof (proj2_sig s) as H. unfold scalar_min, scalar_max, usize_min in *. lia. Qed.

Definition slice_len {T : Type} (s : slice T) : usize :=
  exist _ (Z.of_nat (length (proj1_sig s))) (slice_len_bounds s).

Definition slice_index_usize {T : Type} (x : slice T) (i : usize) : result T :=
  match nth_error (proj1_sig x) (Z.to_nat (to_Z i)) with
  | Some v => Ok v
  | None => Fail_ Failure
  end.

Definition slice_update {T : Type} (x : slice T) (i : usize) (nx : T) : slice T :=
  exist _ (djinn_list_update (proj1_sig x) (Z.to_nat (to_Z i)) nx)
    (eq_ind_r (fun n => Z.of_nat n <= usize_max) (proj2_sig x) (djinn_list_update_length _ _ _)).

Definition slice_update_usize {T : Type} (x : slice T) (i : usize) (nx : T) : result (slice T) :=
  if Z.ltb (to_Z i) (Z.of_nat (length (proj1_sig x))) then Ok (slice_update x i nx) else Fail_ Failure.

(** A list as a slice: it fails only if the list is longer than
    [usize::MAX], which no Rust slice is. *)
Definition slice_of_list {T : Type} (l : list T) : result (slice T) :=
  match sumbool_of_bool (Z.leb (Z.of_nat (length l)) usize_max) with
  | left H => Ok (exist _ l (proj1 (Z.leb_le _ _) H))
  | right _ => Fail_ Failure
  end.

Definition slice_index_mut_usize {T : Type} (s : slice T) (i : usize) :
  result (T * (T -> slice T)) :=
  match slice_index_usize s i with
  | Fail_ e => Fail_ e
  | Ok x => Ok (x, slice_update s i)
  end.

(*** Subslices *)

Lemma array_to_slice_bound {T : Type} {n : usize} (a : array T n) :
  Z.of_nat (length (proj1_sig a)) <= usize_max.
Proof. rewrite (proj2_sig a). pose proof (proj2_sig n) as H. unfold to_Z, scalar_max in *. lia. Qed.

Definition array_to_slice {T : Type} {n : usize} (a : array T n) : slice T :=
  exist _ (proj1_sig a) (array_to_slice_bound a).

(** The array whose elements are the slice's, when the lengths agree (the
    backward function of [array_to_slice]); [a] unchanged otherwise. *)
Definition array_from_slice {T : Type} {n : usize} (a : array T n) (s : slice T) : array T n :=
  match Z.eq_dec (Z.of_nat (length (proj1_sig s))) (to_Z n) with
  | left H => exist _ (proj1_sig s) H
  | right _ => a
  end.

Definition array_to_slice_mut {T : Type} {n : usize} (a : array T n) :
  slice T * (slice T -> array T n) :=
  (array_to_slice a, array_from_slice a)
.

(** [&s[a..b]]: fails (Rust panics) unless [a <= b <= len]. *)
Definition slice_subslice {T : Type} (x : slice T) (r : core_ops_range_Range usize) : result (slice T) :=
  let a := to_Z (core_ops_range_Range_start r) in
  let b := to_Z (core_ops_range_Range_end_ r) in
  let l := proj1_sig x in
  if (a <=? b) && (b <=? Z.of_nat (length l))
  then slice_of_list (firstn (Z.to_nat (b - a)) (skipn (Z.to_nat a) l))
  else Fail_ Failure.

(** Writing [ns] back into [s[a..b]]: [ns] must have the subslice's length. *)
Definition slice_update_subslice {T : Type} (x : slice T) (r : core_ops_range_Range usize) (ns : slice T) : result (slice T) :=
  let a := to_Z (core_ops_range_Range_start r) in
  let b := to_Z (core_ops_range_Range_end_ r) in
  let l := proj1_sig x in
  if (a <=? b) && (b <=? Z.of_nat (length l)) && (Z.of_nat (length (proj1_sig ns)) =? b - a)
  then slice_of_list (firstn (Z.to_nat a) l ++ proj1_sig ns ++ skipn (Z.to_nat b) l)
  else Fail_ Failure.

Definition array_subslice {T : Type} {n : usize} (a : array T n) (r : core_ops_range_Range usize) : result (slice T) :=
  slice_subslice (array_to_slice a) r.

Definition array_update_subslice {T : Type} {n : usize} (a : array T n) (r : core_ops_range_Range usize) (ns : slice T) : result (array T n) :=
  match slice_update_subslice (array_to_slice a) r ns with
  | Ok s => Ok (array_from_slice a s)
  | Fail_ e => Fail_ e
  end.

(*** Vectors *)

Definition alloc_vec_Vec T := { l: list T | Z.of_nat (length l) <= usize_max }.

Definition alloc_vec_Vec_to_list {T: Type} (v: alloc_vec_Vec T) : list T := proj1_sig v.

Definition alloc_vec_Vec_length {T: Type} (v: alloc_vec_Vec T) : Z := Z.of_nat (length (alloc_vec_Vec_to_list v)).

Definition alloc_vec_Vec_new (T: Type) : alloc_vec_Vec T := (exist _ [] le_0_usize_max).

Lemma alloc_vec_Vec_len_in_usize {T} (v: alloc_vec_Vec T) : usize_min <= alloc_vec_Vec_length v <= usize_max.
Proof.
  unfold alloc_vec_Vec_length, usize_min.
  split.
  - lia.
  - apply (proj2_sig v).
Qed.

Definition alloc_vec_Vec_len {T: Type} (v: alloc_vec_Vec T) : usize :=
  exist _ (alloc_vec_Vec_length v) (alloc_vec_Vec_len_in_usize v).

(* djinn: [Vec::deref] (and [Vec::as_slice]), which upstream lacks. A vector
   and a slice are the same bounded list. *)
Definition alloc_vec_Vec_deref {T: Type} (v: alloc_vec_Vec T) : slice T := v.

Lemma alloc_vec_Vec_deref_to_list {T: Type} (v: alloc_vec_Vec T) :
  slice_to_list (alloc_vec_Vec_deref v) = alloc_vec_Vec_to_list v.
Proof. reflexivity. Qed.

Fixpoint list_update {A} (l: list A) (n: nat) (a: A)
  : list A :=
  match l with
  | []     => []
  | x :: t => match n with
    | 0%nat => a :: t
    | S m => x :: (list_update t m a)
end end.

Definition alloc_vec_Vec_bind {A B} (v: alloc_vec_Vec A) (f: list A -> result (list B)) : result (alloc_vec_Vec B) :=
  l <- f (alloc_vec_Vec_to_list v) ;
  match sumbool_of_bool (scalar_le_max Usize (Z.of_nat (length l))) with
  | left H => Ok (exist _ l (scalar_le_max_valid _ _ H))
  | right _ => Fail_ Failure
  end.

Definition alloc_vec_Vec_push {T: Type} (v: alloc_vec_Vec T) (x: T) : result (alloc_vec_Vec T) :=
  alloc_vec_Vec_bind v (fun l => Ok (l ++ [x])).

Definition alloc_vec_Vec_insert {T: Type} (v: alloc_vec_Vec T) (i: usize) (x: T) : result (alloc_vec_Vec T) :=
  alloc_vec_Vec_bind v (fun l =>
    if to_Z i <? Z.of_nat (length l)
    then Ok (list_update l (usize_to_nat i) x)
    else Fail_ Failure).

(* Helper *)
Definition alloc_vec_Vec_index_usize {T : Type} (v : alloc_vec_Vec T) (i : usize) : result T :=
  match nth_error (proj1_sig v) (Z.to_nat (to_Z i)) with
  | Some x => Ok x
  | None => Fail_ Failure
  end.

(* Helper *)
Definition alloc_vec_Vec_update {T : Type} (v : alloc_vec_Vec T) (i : usize) (x : T) : alloc_vec_Vec T :=
  exist _ (djinn_list_update (proj1_sig v) (Z.to_nat (to_Z i)) x)
    (eq_ind_r (fun n => Z.of_nat n <= usize_max) (proj2_sig v) (djinn_list_update_length _ _ _)).
Definition alloc_vec_Vec_update_usize {T : Type} (v : alloc_vec_Vec T) (i : usize) (x : T) : result (alloc_vec_Vec T) :=
  if Z.ltb (to_Z i) (Z.of_nat (length (proj1_sig v))) then Ok (alloc_vec_Vec_update v i x) else Fail_ Failure.

Definition alloc_vec_Vec_index_mut_usize {T : Type} (v: alloc_vec_Vec T) (i: usize) :
  result (T * (T -> alloc_vec_Vec T)) :=
  match alloc_vec_Vec_index_usize v i with
  | Ok x =>
    Ok (x, alloc_vec_Vec_update v i)
  | Fail_ e => Fail_ e
  end.

(* Trait declaration: [core::slice::index::SliceIndex] *)
Record core_slice_index_SliceIndex (Self T Output : Type) := mk_core_slice_index_SliceIndex {
  core_slice_index_SliceIndex_get : Self -> T -> result (option Output);
  core_slice_index_SliceIndex_get_mut :
    Self -> T -> result (option Output * (option Output -> T));
  core_slice_index_SliceIndex_get_unchecked : Self -> const_raw_ptr T -> result (const_raw_ptr Output);
  core_slice_index_SliceIndex_get_unchecked_mut : Self -> mut_raw_ptr T -> result (mut_raw_ptr Output);
  core_slice_index_SliceIndex_index : Self -> T -> result Output;
  core_slice_index_SliceIndex_index_mut :
    Self -> T -> result (Output * (Output -> T));
}.
Arguments mk_core_slice_index_SliceIndex {_ _ _}.
Arguments core_slice_index_SliceIndex_get {_ _ _}.
Arguments core_slice_index_SliceIndex_get_mut {_ _ _}.
Arguments core_slice_index_SliceIndex_get_unchecked {_ _ _}.
Arguments core_slice_index_SliceIndex_get_unchecked_mut {_ _ _}.
Arguments core_slice_index_SliceIndex_index {_ _ _}.
Arguments core_slice_index_SliceIndex_index_mut {_ _ _}.

(* [core::slice::index::[T]::index]: forward function *)
Definition core_slice_index_Slice_index
  {T Idx Output : Type} (inst : core_slice_index_SliceIndex Idx (slice T) Output)
  (s : slice T) (i : Idx) : result Output :=
  x <- inst.(core_slice_index_SliceIndex_get) i s;
  match x with
  | None => Fail_ Failure
  | Some x => Ok x
  end.

(* [core::slice::index::Range:::get]: forward function *)
Definition core_slice_index_SliceIndexRangeUsizeSlice_get {T : Type} (i : core_ops_range_Range usize) (s : slice T) : result (option (slice T)) :=
  match slice_subslice s i with
  | Ok x => Ok (Some x)
  | Fail_ _ => Ok None
  end.

(* [core::slice::index::Range::get_mut]: forward function *)
Definition core_slice_index_SliceIndexRangeUsizeSlice_get_mut {T : Type}
    (i : core_ops_range_Range usize) (s : slice T) :
    result (option (slice T) * (option (slice T) -> slice T)) :=
  match slice_subslice s i with
  | Ok x => Ok (Some x, fun o => match o with
                                 | Some ns => match slice_update_subslice s i ns with Ok s' => s' | Fail_ _ => s end
                                 | None => s end)
  | Fail_ _ => Ok (None, fun _ => s)
  end.

(* [core::slice::index::Range::get_unchecked]: forward function *)
Definition core_slice_index_SliceIndexRangeUsizeSlice_get_unchecked
  {T : Type} :
  core_ops_range_Range usize -> const_raw_ptr (slice T) -> result (const_raw_ptr (slice T)) :=
  (* Don't know what the model should be - for now we always fail to make
     sure code which uses it fails *)
  fun _ _ => Fail_ Failure.

(* [core::slice::index::Range::get_unchecked_mut]: forward function *)
Definition core_slice_index_SliceIndexRangeUsizeSlice_get_unchecked_mut
  {T : Type} :
  core_ops_range_Range usize -> mut_raw_ptr (slice T) -> result (mut_raw_ptr (slice T)) :=
  (* Don't know what the model should be - for now we always fail to make
    sure code which uses it fails *)
  fun _ _ => Fail_ Failure.

(* [core::slice::index::Range::index]: forward function *)
Definition core_slice_index_SliceIndexRangeUsizeSlice_index {T : Type}
    (i : core_ops_range_Range usize) (s : slice T) : result (slice T) :=
  slice_subslice s i.

(* [core::slice::index::Range::index_mut]: forward function *)
Definition core_slice_index_SliceIndexRangeUsizeSlice_index_mut {T : Type}
    (i : core_ops_range_Range usize) (s : slice T) : result (slice T * (slice T -> slice T)) :=
  match slice_subslice s i with
  | Ok x => Ok (x, fun ns => match slice_update_subslice s i ns with Ok s' => s' | Fail_ _ => s end)
  | Fail_ e => Fail_ e
  end.

(* [core::slice::index::[T]::index_mut]: forward function *)
Definition core_slice_index_Slice_index_mut
    {T Idx Output : Type} (inst : core_slice_index_SliceIndex Idx (slice T) Output)
    (s : slice T) (i : Idx) : result (Output * (Output -> slice T)) :=
  inst.(core_slice_index_SliceIndex_index_mut) i s.

(* [core::array::[T; N]::index]: forward function *)
Definition core_array_Array_index
    {T Idx Output : Type} {N : usize} (inst : core_ops_index_Index (slice T) Idx Output)
    (a : array T N) (i : Idx) : result Output :=
  @core_ops_index_Index_index _ _ _ inst (array_to_slice a) i.

(* [core::array::[T; N]::index_mut]: forward function *)
Definition core_array_Array_index_mut
    {T Idx Output : Type} {N : usize} (inst : core_ops_index_IndexMut (slice T) Idx Output)
    (a : array T N) (i : Idx) : result (Output * (Output -> array T N)) :=
  match @core_ops_index_IndexMut_index_mut _ _ _ inst (array_to_slice a) i with
  | Ok (x, back) => Ok (x, fun y => array_from_slice a (back y))
  | Fail_ e => Fail_ e
  end.

(* Trait implementation: [core::slice::index::Range] *)
Definition core_slice_index_SliceIndexRangeUsizeSliceInst (T : Type) :
  core_slice_index_SliceIndex (core_ops_range_Range usize) (slice T) (slice T) := {|
  core_slice_index_SliceIndex_get := core_slice_index_SliceIndexRangeUsizeSlice_get;
  core_slice_index_SliceIndex_get_mut := core_slice_index_SliceIndexRangeUsizeSlice_get_mut;
  core_slice_index_SliceIndex_get_unchecked := core_slice_index_SliceIndexRangeUsizeSlice_get_unchecked;
  core_slice_index_SliceIndex_get_unchecked_mut := core_slice_index_SliceIndexRangeUsizeSlice_get_unchecked_mut;
  core_slice_index_SliceIndex_index := core_slice_index_SliceIndexRangeUsizeSlice_index;
  core_slice_index_SliceIndex_index_mut := core_slice_index_SliceIndexRangeUsizeSlice_index_mut;
|}.

(* Trait implementation: [core::slice::index::[T]] *)
Definition core_ops_index_IndexSliceInst {T Idx Output : Type}
  (inst : core_slice_index_SliceIndex Idx (slice T) Output) :
  core_ops_index_Index (slice T) Idx Output := {|
  core_ops_index_Index_index := core_slice_index_Slice_index inst;
|}.

(* Trait implementation: [core::slice::index::[T]] *)
Definition core_ops_index_IndexMutSliceInst {T Idx Output : Type}
  (inst : core_slice_index_SliceIndex Idx (slice T) Output) :
  core_ops_index_IndexMut (slice T) Idx Output := {|
  core_ops_index_IndexMut_indexInst := core_ops_index_IndexSliceInst inst;
  core_ops_index_IndexMut_index_mut := core_slice_index_Slice_index_mut inst;
|}.

(* Trait implementation: [core::array::[T; N]] *)
Definition core_ops_index_IndexArrayInst {T Idx Output : Type} (N : usize)
  (inst : core_ops_index_Index (slice T) Idx Output) :
  core_ops_index_Index (array T N) Idx Output := {|
  core_ops_index_Index_index := core_array_Array_index inst;
|}.

(* Trait implementation: [core::array::[T; N]] *)
Definition core_ops_index_IndexMutArrayInst {T Idx Output : Type} (N : usize)
  (inst : core_ops_index_IndexMut (slice T) Idx Output) :
  core_ops_index_IndexMut (array T N) Idx Output := {|
  core_ops_index_IndexMut_indexInst := core_ops_index_IndexArrayInst N inst.(core_ops_index_IndexMut_indexInst);
  core_ops_index_IndexMut_index_mut := core_array_Array_index_mut inst;
|}.

(* [core::slice::index::usize::get]: forward function *)
Definition core_slice_index_usize_get {T : Type} (i : usize) (s : slice T) : result (option T) :=
  Ok (nth_error (proj1_sig s) (Z.to_nat (to_Z i))).

(* [core::slice::index::usize::get_mut]: forward function *)
Definition core_slice_index_usize_get_mut {T : Type} (i : usize) (s : slice T) :
    result (option T * (option T -> slice T)) :=
  Ok (nth_error (proj1_sig s) (Z.to_nat (to_Z i)),
      fun o => match o with Some x => slice_update s i x | None => s end).

(* [core::slice::index::usize::get_unchecked]: unsafe code, which the solution never contains *)
Definition core_slice_index_usize_get_unchecked {T : Type} :
    usize -> const_raw_ptr (slice T) -> result (const_raw_ptr T) :=
  fun _ _ => Fail_ Failure.

(* [core::slice::index::usize::get_unchecked_mut]: unsafe code, likewise *)
Definition core_slice_index_usize_get_unchecked_mut {T : Type} :
    usize -> mut_raw_ptr (slice T) -> result (mut_raw_ptr T) :=
  fun _ _ => Fail_ Failure.

(* [core::slice::index::usize::index]: forward function *)
Definition core_slice_index_usize_index {T : Type} (i : usize) (s : slice T) : result T :=
  slice_index_usize s i.

(* [core::slice::index::usize::index_mut]: forward function *)
Definition core_slice_index_usize_index_mut {T : Type} (i : usize) (s : slice T) :
    result (T * (T -> slice T)) :=
  slice_index_mut_usize s i.

(* Trait implementation: [core::slice::index::usize] *)
Definition core_slice_index_SliceIndexUsizeSliceInst (T : Type) :
  core_slice_index_SliceIndex usize (slice T) T := {|
  core_slice_index_SliceIndex_get := core_slice_index_usize_get;
  core_slice_index_SliceIndex_get_mut := core_slice_index_usize_get_mut;
  core_slice_index_SliceIndex_get_unchecked := core_slice_index_usize_get_unchecked;
  core_slice_index_SliceIndex_get_unchecked_mut := core_slice_index_usize_get_unchecked_mut;
  core_slice_index_SliceIndex_index := core_slice_index_usize_index;
  core_slice_index_SliceIndex_index_mut := core_slice_index_usize_index_mut;
|}.

(* [alloc::vec::Vec::index]: forward function (a [Vec] is its slice) *)
Definition alloc_vec_Vec_index {T Idx Output : Type}
    (inst : core_slice_index_SliceIndex Idx (slice T) Output)
    (v : alloc_vec_Vec T) (i : Idx) : result Output :=
  inst.(core_slice_index_SliceIndex_index) i v.

(* [alloc::vec::Vec::index_mut]: forward function *)
Definition alloc_vec_Vec_index_mut {T Idx Output : Type}
    (inst : core_slice_index_SliceIndex Idx (slice T) Output)
    (v : alloc_vec_Vec T) (i : Idx) : result (Output * (Output -> alloc_vec_Vec T)) :=
  inst.(core_slice_index_SliceIndex_index_mut) i v.

(* Trait implementation: [alloc::vec::Vec] *)
Definition alloc_vec_Vec_IndexInst {T Idx Output : Type}
  (inst : core_slice_index_SliceIndex Idx (slice T) Output) :
  core_ops_index_Index (alloc_vec_Vec T) Idx Output := {|
  core_ops_index_Index_index := alloc_vec_Vec_index inst;
|}.

(* Trait implementation: [alloc::vec::Vec] *)
Definition alloc_vec_Vec_IndexMutInst {T Idx Output : Type}
  (inst : core_slice_index_SliceIndex Idx (slice T) Output) :
  core_ops_index_IndexMut (alloc_vec_Vec T) Idx Output := {|
  core_ops_index_IndexMut_indexInst := alloc_vec_Vec_IndexInst inst;
  core_ops_index_IndexMut_index_mut := alloc_vec_Vec_index_mut inst;
|}.

(*** Theorems *)

Lemma alloc_vec_Vec_index_eq : forall {a : Type} (v : alloc_vec_Vec a) (i : usize) (x : a),
  alloc_vec_Vec_index (core_slice_index_SliceIndexUsizeSliceInst a) v i =
    alloc_vec_Vec_index_usize v i.
Proof. reflexivity. Qed.

Lemma alloc_vec_Vec_index_mut_eq : forall {a : Type} (v : alloc_vec_Vec a) (i : usize) (x : a),
  alloc_vec_Vec_index_mut (core_slice_index_SliceIndexUsizeSliceInst a) v i =
    alloc_vec_Vec_index_mut_usize v i.
Proof. reflexivity. Qed.

End Primitives.
