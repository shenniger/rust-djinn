/-  OldSpec.lean — the former first-order lowering of the specification (copied from the previous Spec.lean), under namespace Gzip.Old. The helper modules are written against it; Bridge.lean proves each relation equivalent to the leaf-based Gzip.Spec.
    Regenerated from the specification on every `cargo djinn verify`.

    Every Rust parameter appears here in its mathematical view:
    sequences as `List`, numbers compared through `.val : ℤ`.
    The Aeneas types reappear only in the `impl_correct` obligations. -/
import Aeneas
import Gzip.Vocab

open Aeneas Std Result

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

open scoped Classical

namespace Gzip.Old

/-! ## rel bit -/

def bit_pre (s : List U8) (i : ℤ) : Prop :=
  True

def bit_spec (s : List U8) (i : ℤ) (b : ℤ) : Prop :=
  bit_pre s i ∧
  (0 ≤ i ∧ i < (8 * (s.length : ℤ))) ∧
  b = ((((s[((i / 8) : ℤ).toNat]!).val : ℤ) / (2 ^ ((i % 8) : ℤ).toNat)) % 2)

/-! ## rel field -/

def field_pre (s : List U8) (i : ℤ) (n : ℤ) : Prop :=
  0 ≤ n

def field_spec (s : List U8) (i : ℤ) (n : ℤ) (v : ℤ) : Prop :=
  field_pre s i n ∧
  ((0 ≤ n) →
  ((n = 0 → v = 0) ∧ (¬(n = 0) → (∃ v_call0 : ℤ, bit_spec s i v_call0 ∧ (bit_spec s i v_call0 → (∃ v_call1 : ℤ, field_spec s (i + 1) (n - 1) v_call1 ∧ v = (v_call0 + (2 * v_call1))))))))
termination_by (n : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel code -/

def code_pre (s : List U8) (i : ℤ) (n : ℤ) : Prop :=
  0 ≤ n

def code_spec (s : List U8) (i : ℤ) (n : ℤ) (v : ℤ) : Prop :=
  code_pre s i n ∧
  ((0 ≤ n) →
  ((n = 0 → v = 0) ∧ (¬(n = 0) → (∃ v_call0 : ℤ, code_spec s i (n - 1) v_call0 ∧ (∃ v_call1 : ℤ, bit_spec s ((i + n) - 1) v_call1 ∧ v = ((2 * v_call0) + v_call1))))))
termination_by (n : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel u16le -/

def u16le_pre (s : List U8) (i : ℤ) : Prop :=
  True

def u16le_spec (s : List U8) (i : ℤ) (v : ℤ) : Prop :=
  u16le_pre s i ∧
  (0 ≤ i ∧ (i + 2) ≤ (s.length : ℤ)) ∧
  v = (((s[i.toNat]!).val : ℤ) + (256 * ((s[((i + 1) : ℤ).toNat]!).val : ℤ)))

/-! ## rel u32le -/

def u32le_pre (s : List U8) (i : ℤ) : Prop :=
  True

def u32le_spec (s : List U8) (i : ℤ) (v : ℤ) : Prop :=
  u32le_pre s i ∧
  (∃ v_call0 : ℤ, u16le_spec s i v_call0 ∧ (∃ v_call1 : ℤ, u16le_spec s (i + 2) v_call1 ∧ v = (v_call0 + (65536 * v_call1))))

/-! ## rel shorter -/

def shorter_pre (lens : List U8) (k : ℤ) (n : ℤ) : Prop :=
  (0 ≤ k ∧ k ≤ (lens.length : ℤ))

def shorter_spec (lens : List U8) (k : ℤ) (n : ℤ) (c : ℤ) : Prop :=
  shorter_pre lens k n ∧
  (((0 ≤ k ∧ k ≤ (lens.length : ℤ))) →
  ((k = 0 → c = 0) ∧ (¬(k = 0) → (((1 ≤ ((lens[((k - 1) : ℤ).toNat]!).val : ℤ) ∧ ((lens[((k - 1) : ℤ).toNat]!).val : ℤ) < n) → (∃ v_call0 : ℤ, shorter_spec lens (k - 1) n v_call0 ∧ c = (v_call0 + (2 ^ ((n - ((lens[((k - 1) : ℤ).toNat]!).val : ℤ)) : ℤ).toNat)))) ∧ (¬((1 ≤ ((lens[((k - 1) : ℤ).toNat]!).val : ℤ) ∧ ((lens[((k - 1) : ℤ).toNat]!).val : ℤ) < n)) → shorter_spec lens (k - 1) n c)))))
termination_by (k : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel earlier -/

def earlier_pre (lens : List U8) (k : ℤ) (n : ℤ) : Prop :=
  (0 ≤ k ∧ k ≤ (lens.length : ℤ))

def earlier_spec (lens : List U8) (k : ℤ) (n : ℤ) (c : ℤ) : Prop :=
  earlier_pre lens k n ∧
  (((0 ≤ k ∧ k ≤ (lens.length : ℤ))) →
  ((k = 0 → c = 0) ∧ (¬(k = 0) → ((((lens[((k - 1) : ℤ).toNat]!).val : ℤ) = n → (∃ v_call0 : ℤ, earlier_spec lens (k - 1) n v_call0 ∧ c = (v_call0 + 1))) ∧ (¬(((lens[((k - 1) : ℤ).toNat]!).val : ℤ) = n) → earlier_spec lens (k - 1) n c)))))
termination_by (k : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel codeword -/

def codeword_pre (lens : List U8) (sym : ℤ) : Prop :=
  True

def codeword_spec (lens : List U8) (sym : ℤ) (c : ℤ) : Prop :=
  codeword_pre lens sym ∧
  (0 ≤ sym ∧ sym < (lens.length : ℤ)) ∧
  (∃ v_call0 : ℤ, shorter_spec lens (lens.length : ℤ) ((lens[sym.toNat]!).val : ℤ) v_call0 ∧ (∃ v_call1 : ℤ, earlier_spec lens sym ((lens[sym.toNat]!).val : ℤ) v_call1 ∧ c = (v_call0 + v_call1)))

/-! ## rel valid -/

def valid_pre (lens : List U8) (n : ℤ) : Prop :=
  0 ≤ n

def valid_spec (lens : List U8) (n : ℤ) (b : Bool) : Prop :=
  valid_pre lens n ∧
  (b = true ↔ ((∀ l, l ∈ lens → (l.val : ℤ) ≤ n) ∧ (∃ v_call0 : ℤ, shorter_spec lens (lens.length : ℤ) (n + 1) v_call0 ∧ v_call0 ≤ (2 ^ ((n + 1) : ℤ).toNat))))

/-! ## rel symbol -/

def symbol_pre (s : List U8) (i : ℤ) (lens : List U8) : Prop :=
  True

def symbol_spec (s : List U8) (i : ℤ) (lens : List U8) (sym : ℤ) : Prop :=
  symbol_pre s i lens ∧
  (0 ≤ sym ∧ sym < (lens.length : ℤ)) ∧
  1 ≤ ((lens[sym.toNat]!).val : ℤ) ∧
  (∃ v_call0 : ℤ, codeword_spec lens sym v_call0 ∧ code_spec s i ((lens[sym.toNat]!).val : ℤ) v_call0)

/-! ## rel fixedlen -/

def fixedlen_pre (sym : ℤ) : Prop :=
  True

def fixedlen_spec (sym : ℤ) (n : ℤ) : Prop :=
  fixedlen_pre sym ∧
  n = (if sym < 144 then 8 else (if sym < 256 then 9 else (if sym < 280 then 7 else 8 : ℤ) : ℤ) : ℤ)

/-! ## rel fixedlit -/

def fixedlit_pre : Prop :=
  True

def fixedlit_spec (lens : List U8) : Prop :=
  fixedlit_pre ∧
  (lens.length : ℤ) = 288 ∧
  (∀ k : ℤ, 0 ≤ k → k < 288 → (∃ v_out0 : ℤ, fixedlen_spec k v_out0 ∧ v_out0 = ((lens[k.toNat]!).val : ℤ)))

/-! ## rel fixeddist -/

def fixeddist_pre : Prop :=
  True

def fixeddist_spec (lens : List U8) : Prop :=
  fixeddist_pre ∧
  (lens.length : ℤ) = 32 ∧
  (∀ l, l ∈ lens → (l.val : ℤ) = 5)

/-! ## rel lextra -/

def lextra_pre (k : ℤ) : Prop :=
  True

def lextra_spec (k : ℤ) (e : ℤ) : Prop :=
  lextra_pre k ∧
  (0 ≤ k ∧ k ≤ 28) ∧
  (((k < 8 ∨ k = 28) → e = 0) ∧ (¬((k < 8 ∨ k = 28)) → e = ((k / 4) - 1)))

/-! ## rel lbase -/

def lbase_pre (k : ℤ) : Prop :=
  0 ≤ k

def lbase_spec (k : ℤ) (b : ℤ) : Prop :=
  lbase_pre k ∧
  ((0 ≤ k) →
  (k ≤ 28 ∧ (k ≤ 28 → ((k = 0 → b = 3) ∧ (¬(k = 0) → ((k = 28 → b = 258) ∧ (¬(k = 28) → (∃ v_call0 : ℤ, lbase_spec (k - 1) v_call0 ∧ (∃ v_call1 : ℤ, lextra_spec (k - 1) v_call1 ∧ b = (v_call0 + (2 ^ v_call1.toNat)))))))))))
termination_by (k : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel dextra -/

def dextra_pre (k : ℤ) : Prop :=
  True

def dextra_spec (k : ℤ) (e : ℤ) : Prop :=
  dextra_pre k ∧
  (0 ≤ k ∧ k ≤ 29) ∧
  ((k < 4 → e = 0) ∧ (¬(k < 4) → e = ((k / 2) - 1)))

/-! ## rel dbase -/

def dbase_pre (k : ℤ) : Prop :=
  0 ≤ k

def dbase_spec (k : ℤ) (b : ℤ) : Prop :=
  dbase_pre k ∧
  ((0 ≤ k) →
  (k ≤ 29 ∧ (k ≤ 29 → ((k = 0 → b = 1) ∧ (¬(k = 0) → (∃ v_call0 : ℤ, dbase_spec (k - 1) v_call0 ∧ (∃ v_call1 : ℤ, dextra_spec (k - 1) v_call1 ∧ b = (v_call0 + (2 ^ v_call1.toNat)))))))))
termination_by (k : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre, dextra_pre, dextra_spec, dbase_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel append -/

def append_pre (prev : List U8) (x : ℤ) : Prop :=
  True

def append_spec (prev : List U8) (x : ℤ) (out : List U8) : Prop :=
  append_pre prev x ∧
  (out.length : ℤ) = ((prev.length : ℤ) + 1) ∧
  ((out.drop 0).take ((prev.length : ℤ) : ℤ).toNat) = prev ∧
  ((out[((prev.length : ℤ) : ℤ).toNat]!).val : ℤ) = x

/-! ## rel copy -/

def copy_pre (prev : List U8) (d : ℤ) (len : ℤ) : Prop :=
  True

def copy_spec (prev : List U8) (d : ℤ) (len : ℤ) (out : List U8) : Prop :=
  copy_pre prev d len ∧
  (1 ≤ d ∧ d ≤ (prev.length : ℤ)) ∧
  (out.length : ℤ) = ((prev.length : ℤ) + len) ∧
  ((out.drop 0).take ((prev.length : ℤ) : ℤ).toNat) = prev ∧
  (∀ k : ℤ, (prev.length : ℤ) ≤ k → k < (out.length : ℤ) → out[k.toNat]! = out[((k - d) : ℤ).toNat]!)

/-! ## rel symbols -/

def symbols_pre (s : List U8) (i : ℤ) (lit : List U8) (dist : List U8) (prev : List U8) (out : List U8) : Prop :=
  True

def symbols_spec (s : List U8) (i : ℤ) (lit : List U8) (dist : List U8) (prev : List U8) (out : List U8) (j : ℤ) : Prop :=
  symbols_pre s i lit dist prev out ∧
  (True →
  (∃ (sym : ℤ) (a : ℤ), (symbol_spec s i lit sym ∧ (symbol_spec s i lit sym → (a = (i + ((lit[sym.toNat]!).val : ℤ)) ∧ (a = (i + ((lit[sym.toNat]!).val : ℤ)) → ((i < a ∧ a ≤ (8 * (s.length : ℤ))) ∧ ((i < a ∧ a ≤ (8 * (s.length : ℤ))) → ((sym = 256 → (out = prev ∧ j = a)) ∧ (¬(sym = 256) → ((sym < 256 → (∃ v_call19 : List U8, append_spec prev sym v_call19 ∧ (append_spec prev sym v_call19 → symbols_spec s a lit dist v_call19 out j))) ∧ (¬(sym < 256) → (∃ (len : ℤ) (b : ℤ) (dc : ℤ) (d : ℤ) (c : ℤ), ((∃ v_call29 : ℤ, lbase_spec (sym - 257) v_call29 ∧ (∃ v_call30 : ℤ, lextra_spec (sym - 257) v_call30 ∧ (∃ v_call31 : ℤ, field_spec s a v_call30 v_call31 ∧ len = (v_call29 + v_call31)))) ∧ ((∃ v_call29 : ℤ, lbase_spec (sym - 257) v_call29 ∧ (∃ v_call30 : ℤ, lextra_spec (sym - 257) v_call30 ∧ (∃ v_call31 : ℤ, field_spec s a v_call30 v_call31 ∧ len = (v_call29 + v_call31)))) → ((∃ v_call32 : ℤ, lextra_spec (sym - 257) v_call32 ∧ b = (a + v_call32)) ∧ ((∃ v_call32 : ℤ, lextra_spec (sym - 257) v_call32 ∧ b = (a + v_call32)) → (symbol_spec s b dist dc ∧ (symbol_spec s b dist dc → ((∃ v_call33 : ℤ, dbase_spec dc v_call33 ∧ (∃ v_call34 : ℤ, dextra_spec dc v_call34 ∧ (∃ v_call35 : ℤ, field_spec s (b + ((dist[dc.toNat]!).val : ℤ)) v_call34 v_call35 ∧ d = (v_call33 + v_call35)))) ∧ ((∃ v_call33 : ℤ, dbase_spec dc v_call33 ∧ (∃ v_call34 : ℤ, dextra_spec dc v_call34 ∧ (∃ v_call35 : ℤ, field_spec s (b + ((dist[dc.toNat]!).val : ℤ)) v_call34 v_call35 ∧ d = (v_call33 + v_call35)))) → ((∃ v_call36 : ℤ, dextra_spec dc v_call36 ∧ c = ((b + ((dist[dc.toNat]!).val : ℤ)) + v_call36)) ∧ ((∃ v_call36 : ℤ, dextra_spec dc v_call36 ∧ c = ((b + ((dist[dc.toNat]!).val : ℤ)) + v_call36)) → ((a < c ∧ c ≤ (8 * (s.length : ℤ))) ∧ ((a < c ∧ c ≤ (8 * (s.length : ℤ))) → (∃ v_call37 : List U8, copy_spec prev d len v_call37 ∧ (copy_spec prev d len v_call37 → symbols_spec s c lit dist v_call37 out j)))))))))))))))))))))))))))
termination_by (((8 * (s.length : ℤ)) - i) : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre, dextra_pre, dextra_spec, dbase_pre, append_pre, append_spec, copy_pre, copy_spec, symbols_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel stored -/

def stored_pre (s : List U8) (i : ℤ) (prev : List U8) (out : List U8) : Prop :=
  True

def stored_spec (s : List U8) (i : ℤ) (prev : List U8) (out : List U8) (j : ℤ) : Prop :=
  stored_pre s i prev out ∧
  (∃ (a : ℤ) (len : ℤ), (a = ((i + 7) / 8) ∧ u16le_spec s a len ∧ u16le_spec s (a + 2) (65535 - len) ∧ ((a + 4) + len) ≤ (s.length : ℤ) ∧ (out.length : ℤ) = ((prev.length : ℤ) + len) ∧ ((out.drop 0).take ((prev.length : ℤ) : ℤ).toNat) = prev ∧ ((out.drop ((prev.length : ℤ) : ℤ).toNat).take ((out.length : ℤ) - (prev.length : ℤ) : ℤ).toNat) = ((s.drop ((a + 4) : ℤ).toNat).take (((a + 4) + len) - (a + 4) : ℤ).toNat) ∧ j = (8 * ((a + 4) + len))))

/-! ## rel lengths -/

def lengths_pre (s : List U8) (i : ℤ) (cl : List U8) (p : ℤ) (all : List U8) : Prop :=
  (0 ≤ p ∧ p ≤ (all.length : ℤ))

def lengths_spec (s : List U8) (i : ℤ) (cl : List U8) (p : ℤ) (all : List U8) (j : ℤ) : Prop :=
  lengths_pre s i cl p all ∧
  (((0 ≤ p ∧ p ≤ (all.length : ℤ))) →
  ((p = (all.length : ℤ) → j = i) ∧ (¬(p = (all.length : ℤ)) → (∃ (sym : ℤ) (a : ℤ) (n : ℤ), (symbol_spec s i cl sym ∧ (symbol_spec s i cl sym → (a = (i + ((cl[sym.toNat]!).val : ℤ)) ∧ (a = (i + ((cl[sym.toNat]!).val : ℤ)) → ((sym < 16 → (n = 1 ∧ (n = 1 → ((∀ k : ℤ, p ≤ k → k < (p + n) → ((all[k.toNat]!).val : ℤ) = sym) ∧ ((∀ k : ℤ, p ≤ k → k < (p + n) → ((all[k.toNat]!).val : ℤ) = sym) → lengths_spec s a cl (p + n) all j))))) ∧ (¬(sym < 16) → ((sym = 16 → (1 ≤ p ∧ (1 ≤ p → ((∃ v_call3 : ℤ, field_spec s a 2 v_call3 ∧ n = (3 + v_call3)) ∧ ((∃ v_call3 : ℤ, field_spec s a 2 v_call3 ∧ n = (3 + v_call3)) → ((p < (p + n) ∧ (p + n) ≤ (all.length : ℤ)) ∧ ((p < (p + n) ∧ (p + n) ≤ (all.length : ℤ)) → ((∀ k : ℤ, p ≤ k → k < (p + n) → all[k.toNat]! = all[((p - 1) : ℤ).toNat]!) ∧ ((∀ k : ℤ, p ≤ k → k < (p + n) → all[k.toNat]! = all[((p - 1) : ℤ).toNat]!) → lengths_spec s (a + 2) cl (p + n) all j))))))))) ∧ (¬(sym = 16) → ((sym = 17 → ((∃ v_call4 : ℤ, field_spec s a 3 v_call4 ∧ n = (3 + v_call4)) ∧ ((∃ v_call4 : ℤ, field_spec s a 3 v_call4 ∧ n = (3 + v_call4)) → ((p < (p + n) ∧ (p + n) ≤ (all.length : ℤ)) ∧ ((p < (p + n) ∧ (p + n) ≤ (all.length : ℤ)) → ((∀ k : ℤ, p ≤ k → k < (p + n) → ((all[k.toNat]!).val : ℤ) = 0) ∧ ((∀ k : ℤ, p ≤ k → k < (p + n) → ((all[k.toNat]!).val : ℤ) = 0) → lengths_spec s (a + 3) cl (p + n) all j))))))) ∧ (¬(sym = 17) → (sym = 18 ∧ (sym = 18 → ((∃ v_call5 : ℤ, field_spec s a 7 v_call5 ∧ n = (11 + v_call5)) ∧ ((∃ v_call5 : ℤ, field_spec s a 7 v_call5 ∧ n = (11 + v_call5)) → ((p < (p + n) ∧ (p + n) ≤ (all.length : ℤ)) ∧ ((p < (p + n) ∧ (p + n) ≤ (all.length : ℤ)) → ((∀ k : ℤ, p ≤ k → k < (p + n) → ((all[k.toNat]!).val : ℤ) = 0) ∧ ((∀ k : ℤ, p ≤ k → k < (p + n) → ((all[k.toNat]!).val : ℤ) = 0) → lengths_spec s (a + 7) cl (p + n) all j))))))))))))))))))))))
termination_by (((all.length : ℤ) - p) : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre, dextra_pre, dextra_spec, dbase_pre, append_pre, append_spec, copy_pre, copy_spec, symbols_pre, stored_pre, stored_spec, lengths_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel tables -/

def tables_pre (s : List U8) (i : ℤ) (lit : List U8) (dist : List U8) : Prop :=
  True

def tables_spec (s : List U8) (i : ℤ) (lit : List U8) (dist : List U8) (j : ℤ) : Prop :=
  tables_pre s i lit dist ∧
  (∃ (hclen : ℤ) (cl : List U8) (all : List U8), ((∃ v_call4 : ℤ, field_spec s i 5 v_call4 ∧ (lit.length : ℤ) = (257 + v_call4)) ∧ (∃ v_call5 : ℤ, field_spec s (i + 5) 5 v_call5 ∧ (dist.length : ℤ) = (1 + v_call5)) ∧ (∃ v_call6 : ℤ, field_spec s (i + 10) 4 v_call6 ∧ hclen = (4 + v_call6)) ∧ (cl.length : ℤ) = 19 ∧ (∀ k : ℤ, 0 ≤ k → k < 19 → ((k < hclen → (∃ v_out7 : ℤ, field_spec s ((i + 14) + (3 * k)) 3 v_out7 ∧ v_out7 = ((cl[([16#u8, 17#u8, 18#u8, 0#u8, 8#u8, 7#u8, 9#u8, 6#u8, 10#u8, 5#u8, 11#u8, 4#u8, 12#u8, 3#u8, 13#u8, 2#u8, 14#u8, 1#u8, 15#u8][k.toNat]!).val]!).val : ℤ))) ∧ (¬(k < hclen) → ((cl[([16#u8, 17#u8, 18#u8, 0#u8, 8#u8, 7#u8, 9#u8, 6#u8, 10#u8, 5#u8, 11#u8, 4#u8, 12#u8, 3#u8, 13#u8, 2#u8, 14#u8, 1#u8, 15#u8][k.toNat]!).val]!).val : ℤ) = 0))) ∧ valid_spec cl 7 true ∧ (all.length : ℤ) = ((lit.length : ℤ) + (dist.length : ℤ)) ∧ ((all.drop 0).take ((lit.length : ℤ) : ℤ).toNat) = lit ∧ ((all.drop ((lit.length : ℤ) : ℤ).toNat).take ((all.length : ℤ) - (lit.length : ℤ) : ℤ).toNat) = dist ∧ lengths_spec s ((i + 14) + (3 * hclen)) cl 0 all j ∧ valid_spec lit 15 true ∧ valid_spec dist 15 true))

/-! ## rel block -/

def block_pre (s : List U8) (i : ℤ) (prev : List U8) (out : List U8) : Prop :=
  True

def block_spec (s : List U8) (i : ℤ) (prev : List U8) (out : List U8) (j : ℤ) : Prop :=
  block_pre s i prev out ∧
  ((field_spec s i 2 0 → stored_spec s (i + 2) prev out j) ∧ (¬(field_spec s i 2 0) → ((field_spec s i 2 1 → (∃ v_call0 : List U8, fixedlit_spec  v_call0 ∧ (∃ v_call1 : List U8, fixeddist_spec  v_call1 ∧ symbols_spec s (i + 2) v_call0 v_call1 prev out j))) ∧ (¬(field_spec s i 2 1) → (field_spec s i 2 2 ∧ (∃ (lit : List U8) (dist : List U8) (k : ℤ), (tables_spec s (i + 2) lit dist k ∧ symbols_spec s k lit dist prev out j)))))))

/-! ## rel blocks -/

def blocks_pre (s : List U8) (i : ℤ) (prev : List U8) (out : List U8) : Prop :=
  True

def blocks_spec (s : List U8) (i : ℤ) (prev : List U8) (out : List U8) (j : ℤ) : Prop :=
  blocks_pre s i prev out ∧
  (True →
  ((bit_spec s i 0 → (∃ (mid : List U8) (k : ℤ), (block_spec s (i + 1) prev mid k ∧ (block_spec s (i + 1) prev mid k → ((i < k ∧ k ≤ (8 * (s.length : ℤ))) ∧ ((i < k ∧ k ≤ (8 * (s.length : ℤ))) → blocks_spec s k mid out j)))))) ∧ (¬(bit_spec s i 0) → block_spec s (i + 1) prev out j)))
termination_by (((8 * (s.length : ℤ)) - i) : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre, dextra_pre, dextra_spec, dbase_pre, append_pre, append_spec, copy_pre, copy_spec, symbols_pre, stored_pre, stored_spec, lengths_pre, tables_pre, tables_spec, block_pre, block_spec, blocks_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel xor -/

def xor_pre (a : ℤ) (b : ℤ) : Prop :=
  (0 ≤ a ∧ 0 ≤ b)

def xor_spec (a : ℤ) (b : ℤ) (c : ℤ) : Prop :=
  xor_pre a b ∧
  (((0 ≤ a ∧ 0 ≤ b)) →
  (((a = 0 ∧ b = 0) → c = 0) ∧ (¬((a = 0 ∧ b = 0)) → (∃ v_call0 : ℤ, xor_spec (a / 2) (b / 2) v_call0 ∧ c = (((a + b) % 2) + (2 * v_call0))))))
termination_by ((a + b) : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre, dextra_pre, dextra_spec, dbase_pre, append_pre, append_spec, copy_pre, copy_spec, symbols_pre, stored_pre, stored_spec, lengths_pre, tables_pre, tables_spec, block_pre, block_spec, blocks_pre, xor_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel crcbit -/

def crcbit_pre (c : ℤ) : Prop :=
  0 ≤ c

def crcbit_spec (c : ℤ) (d : ℤ) : Prop :=
  crcbit_pre c ∧
  (((c % 2) = 1 → xor_spec (c / 2) 3988292384 d) ∧ (¬((c % 2) = 1) → d = (c / 2)))

/-! ## rel crcbits -/

def crcbits_pre (c : ℤ) (n : ℤ) : Prop :=
  (0 ≤ c ∧ 0 ≤ n)

def crcbits_spec (c : ℤ) (n : ℤ) (d : ℤ) : Prop :=
  crcbits_pre c n ∧
  (((0 ≤ c ∧ 0 ≤ n)) →
  ((n = 0 → d = c) ∧ (¬(n = 0) → (∃ v_call0 : ℤ, crcbits_spec c (n - 1) v_call0 ∧ crcbit_spec v_call0 d))))
termination_by (n : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre, dextra_pre, dextra_spec, dbase_pre, append_pre, append_spec, copy_pre, copy_spec, symbols_pre, stored_pre, stored_spec, lengths_pre, tables_pre, tables_spec, block_pre, block_spec, blocks_pre, xor_pre, crcbit_pre, crcbit_spec, crcbits_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## rel crcreg -/

def crcreg_pre (data : List U8) (n : ℤ) : Prop :=
  (0 ≤ n ∧ n ≤ (data.length : ℤ))

def crcreg_spec (data : List U8) (n : ℤ) (c : ℤ) : Prop :=
  crcreg_pre data n ∧
  (((0 ≤ n ∧ n ≤ (data.length : ℤ))) →
  ((n = 0 → c = 4294967295) ∧ (¬(n = 0) → (∃ v_call0 : ℤ, crcreg_spec data (n - 1) v_call0 ∧ (∃ v_call1 : ℤ, xor_spec v_call0 ((data[((n - 1) : ℤ).toNat]!).val : ℤ) v_call1 ∧ crcbits_spec v_call1 8 c)))))
termination_by (n : ℤ).toNat
decreasing_by all_goals (simp_wf; (try simp only [List.getElem!_eq_getElem?_getD] at *); first | ((try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega) | ( (try simp only [bit_pre, bit_spec, field_pre, code_pre, u16le_pre, u16le_spec, u32le_pre, u32le_spec, shorter_pre, earlier_pre, codeword_pre, codeword_spec, valid_pre, valid_spec, symbol_pre, symbol_spec, fixedlen_pre, fixedlen_spec, fixedlit_pre, fixedlit_spec, fixeddist_pre, fixeddist_spec, lextra_pre, lextra_spec, lbase_pre, dextra_pre, dextra_spec, dbase_pre, append_pre, append_spec, copy_pre, copy_spec, symbols_pre, stored_pre, stored_spec, lengths_pre, tables_pre, tables_spec, block_pre, block_spec, blocks_pre, xor_pre, crcbit_pre, crcbit_spec, crcbits_pre, crcreg_pre] at *); (try simp only [List.length_take, List.length_drop, List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_reverse, eq_self_iff_true, true_iff, iff_true, true_and, and_true] at *); omega))

/-! ## func crc32 -/

def crc32_pre (data : List U8) : Prop :=
  True

def crc32_spec (data : List U8) (c : U32) : Prop :=
  crc32_pre data ∧
  (∃ v_call0 : ℤ, crcreg_spec data (data.length : ℤ) v_call0 ∧ (∃ v_out1 : ℤ, xor_spec v_call0 4294967295 v_out1 ∧ v_out1 = (c.val : ℤ)))

/-! ## rel flag -/

def flag_pre (f : ℤ) (k : ℤ) : Prop :=
  0 ≤ k

def flag_spec (f : ℤ) (k : ℤ) (b : Bool) : Prop :=
  flag_pre f k ∧
  (b = true ↔ ((f / (2 ^ k.toNat)) % 2) = 1)

/-! ## rel zero -/

def zero_pre (s : List U8) (i : ℤ) : Prop :=
  True

def zero_spec (s : List U8) (i : ℤ) (z : ℤ) : Prop :=
  zero_pre s i ∧
  ((0 ≤ i ∧ i ≤ z) ∧ z < (s.length : ℤ)) ∧
  ((s[z.toNat]!).val : ℤ) = 0 ∧
  (∀ k : ℤ, i ≤ k → k < z → ((s[k.toNat]!).val : ℤ) ≠ 0)

/-! ## rel header -/

def header_pre (s : List U8) : Prop :=
  True

def header_spec (s : List U8) (n : ℤ) : Prop :=
  header_pre s ∧
  10 ≤ (s.length : ℤ) ∧
  ((((s[0]!).val : ℤ) = 31 ∧ ((s[1]!).val : ℤ) = 139) ∧ ((s[2]!).val : ℤ) = 8) ∧
  ((s[3]!).val : ℤ) < 32 ∧
  (∃ (a : ℤ) (b : ℤ) (c : ℤ), (((flag_spec ((s[3]!).val : ℤ) 2 true → (∃ v_call3 : ℤ, u16le_spec s 10 v_call3 ∧ a = (12 + v_call3))) ∧ (¬(flag_spec ((s[3]!).val : ℤ) 2 true) → a = 10)) ∧ ((flag_spec ((s[3]!).val : ℤ) 3 true → (∃ v_call4 : ℤ, zero_spec s a v_call4 ∧ b = (v_call4 + 1))) ∧ (¬(flag_spec ((s[3]!).val : ℤ) 3 true) → b = a)) ∧ ((flag_spec ((s[3]!).val : ℤ) 4 true → (∃ v_call5 : ℤ, zero_spec s b v_call5 ∧ c = (v_call5 + 1))) ∧ (¬(flag_spec ((s[3]!).val : ℤ) 4 true) → c = b)) ∧ ((flag_spec ((s[3]!).val : ℤ) 1 true → n = (c + 2)) ∧ (¬(flag_spec ((s[3]!).val : ℤ) 1 true) → n = c)) ∧ n ≤ (s.length : ℤ)))

/-! ## rel member -/

def member_pre (s : List U8) : Prop :=
  True

def member_spec (s : List U8) (out : List U8) : Prop :=
  member_pre s ∧
  (∃ (h : ℤ) (j : ℤ) (t : ℤ), (header_spec s h ∧ blocks_spec s (8 * h) ([] : List U8) out j ∧ t = ((j + 7) / 8) ∧ (s.length : ℤ) = (t + 8) ∧ (∃ v_call2 : U32, crc32_spec out v_call2 ∧ (∃ v_out3 : ℤ, u32le_spec s t v_out3 ∧ v_out3 = (v_call2.val : ℤ))) ∧ u32le_spec s (t + 4) ((out.length : ℤ) % 4294967296)))

/-! ## func decompress -/

def decompress_pre (s : List U8) : Prop :=
  True

def decompress_spec (s : List U8) (r : Option (List U8)) : Prop :=
  decompress_pre s ∧
  (r.isSome = true ↔ ((True ∧ ∃ (o0 : List U8), member_spec s o0) ∧ (∃ v_call0 : List U8, member_spec s v_call0 ∧ (v_call0.length : ℤ) ≤ 1073741824))) ∧
  (r.isSome = true → member_spec s r.get!)

/-! ## func compress -/

def compress_pre (data : List U8) (level : U8) : Prop :=
  (data.length : ℤ) ≤ 1073741824

def compress_body (data : List U8) (level : U8) (o : (List U8) → U8 → List U8) (out : List U8) : Prop :=
  compress_pre data level ∧
  (∃ v_out0 : Option (List U8), decompress_spec (o data level) v_out0 ∧ v_out0 = (some data)) ∧
  out = (o data level) ∧
  (out.length : ℤ) ≥ 18 ∧
  ((out.drop 0).take 8) = [31#u8, 139#u8, 8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ∧
  ((out[8]!).val : ℤ) = (if (level.val : ℤ) = 0 then 0 else (if (level.val : ℤ) < 5 then 4 else 2 : ℤ) : ℤ) ∧
  ((out[9]!).val : ℤ) = 255

/-- `compress` is weakly specified: the implementer chooses `o` — each a function of
    the inputs and of the `for` variables around its statement (or call site) -/
def compress_spec (data : List U8) (level : U8) (out : List U8) : Prop :=
  ∃ (o : (List U8) → U8 → List U8), compress_body data level o out

end Gzip.Old
