/-
  lib/IntLe.lean — T46 shared library, cycle 108: core integer order lemmas (axiom-free versions).

  Core Int.le_refl, le_trans, le_antisymm, le_total, add_le_add, mul_nonneg, neg_le_neg, lt_irrefl, le_of_lt, ofNat_le … all
  depend on propext (checked). Core a ≤ b is by definition NonNeg (b − a), so rewrite b − a = ofNat n and use lib_int:
    le_mk / le_ex              a ≤ b ↔ ∃ n, b − a = ofNat n
    le_refl', le_trans', le_antisymm', le_total'
    add_le_add', add_le_add_left', add_le_add_right', neg_le_neg', sub_nonneg_of_le, le_of_sub_nonneg
    mul_nonneg', mul_le_mul_left', mul_le_mul_right'
    lt_irrefl', le_of_lt', lt_of_le_of_lt', lt_of_lt_of_le', lt_iff_add_one
    ofNat_le_of, le_of_ofNat_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.IntOrder
import lib.NatSub

namespace LibIntLe
open LibInt

theorem le_mk {a b : Int} (n : Nat) (h : b - a = Int.ofNat n) : a ≤ b := by
  show Int.NonNeg (b - a); rw [h]; exact Int.NonNeg.mk n

theorem le_ex {a b : Int} (h : a ≤ b) : ∃ n, b - a = Int.ofNat n := LibIntOrder.nonneg_ofNat h

theorem le_refl' (a : Int) : a ≤ a := le_mk 0 (by lib_int)

theorem le_trans' {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  obtain ⟨n, hn⟩ := le_ex h1
  obtain ⟨m, hm⟩ := le_ex h2
  exact le_mk (n + m) (by
    calc c - a = (c - b) + (b - a) := by lib_int
      _ = Int.ofNat m + Int.ofNat n := by rw [hm, hn]
      _ = Int.ofNat (n + m) := by lib_int)

theorem ofNat_add_eq_zero {n m : Nat} (h : Int.ofNat n + Int.ofNat m = 0) : n = 0 := by
  have h' : Int.ofNat (n + m) = Int.ofNat 0 := h
  have := Int.ofNat.inj h'
  cases n with
  | zero => rfl
  | succ k =>
    have e : (k + m) + 1 = 0 := by rw [show (k + m) + 1 = k + 1 + m by lib_nat]; exact this
    exact Nat.noConfusion e

theorem le_antisymm' {a b : Int} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  obtain ⟨n, hn⟩ := le_ex h1
  obtain ⟨m, hm⟩ := le_ex h2
  have hs : Int.ofNat n + Int.ofNat m = 0 := by rw [← hn, ← hm]; lib_int
  have hn0 := ofNat_add_eq_zero hs
  rw [hn0] at hn
  calc a = a + (b - a) - 0 := by rw [hn]; lib_int
    _ = b := by lib_int

theorem le_total' (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases h : b - a with
  | ofNat n => exact Or.inl (le_mk n h)
  | negSucc k =>
    right
    exact le_mk (k + 1) (by
      calc a - b = -(b - a) := by lib_int
        _ = -(Int.negSucc k) := by rw [h]
        _ = Int.ofNat (k + 1) := rfl)

theorem add_le_add' {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  obtain ⟨n, hn⟩ := le_ex h1
  obtain ⟨m, hm⟩ := le_ex h2
  exact le_mk (n + m) (by
    calc b + d - (a + c) = (b - a) + (d - c) := by lib_int
      _ = Int.ofNat n + Int.ofNat m := by rw [hn, hm]
      _ = Int.ofNat (n + m) := by lib_int)

theorem add_le_add_left' {a b : Int} (c : Int) (h : a ≤ b) : c + a ≤ c + b := add_le_add' (le_refl' c) h
theorem add_le_add_right' {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c := add_le_add' h (le_refl' c)

theorem neg_le_neg' {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  obtain ⟨n, hn⟩ := le_ex h
  exact le_mk n (by rw [← hn]; lib_int)

theorem sub_nonneg_of_le {a b : Int} (h : b ≤ a) : 0 ≤ a - b := by
  obtain ⟨n, hn⟩ := le_ex h
  exact le_mk n (by rw [← hn]; lib_int)

theorem le_of_sub_nonneg {a b : Int} (h : 0 ≤ a - b) : b ≤ a := by
  obtain ⟨n, hn⟩ := le_ex h
  exact le_mk n (by rw [← hn]; lib_int)

theorem mul_nonneg' {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨n, hn⟩ := le_ex ha
  obtain ⟨m, hm⟩ := le_ex hb
  exact le_mk (n * m) (by
    calc a * b - 0 = (a - 0) * (b - 0) := by lib_int
      _ = Int.ofNat n * Int.ofNat m := by rw [hn, hm]
      _ = Int.ofNat (n * m) := rfl)

theorem mul_le_mul_left' {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have := mul_nonneg' hc (sub_nonneg_of_le h)
  exact le_of_sub_nonneg (by rw [show c * b - c * a = c * (b - a) by lib_int]; exact this)

theorem mul_le_mul_right' {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [show a * c = c * a by lib_int, show b * c = c * b by lib_int]; exact mul_le_mul_left' hc h

theorem lt_iff_add_one {a b : Int} (h : a + 1 ≤ b) : a < b := h

theorem lt_irrefl' (a : Int) : ¬ a < a := by
  intro h
  obtain ⟨n, hn⟩ := le_ex (show a + 1 ≤ a from h)
  have : Int.ofNat n = -Int.ofNat 1 := by rw [← hn]; lib_int
  exact Int.noConfusion (this.trans (rfl : -Int.ofNat 1 = Int.negSucc 0))

theorem le_of_lt' {a b : Int} (h : a < b) : a ≤ b :=
  le_trans' (le_mk 1 (by lib_int)) (show a + 1 ≤ b from h)

theorem lt_of_le_of_lt' {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  show a + 1 ≤ c from le_trans' (add_le_add_right' 1 h1) h2

theorem lt_of_lt_of_le' {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  show a + 1 ≤ c from le_trans' (show a + 1 ≤ b from h1) h2

theorem ofNat_le_of {m n : Nat} (h : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  obtain ⟨c, rfl⟩ := LibNatSub.le_ex h
  exact le_mk c (by lib_int)

theorem le_of_ofNat_le {m n : Nat} (h : Int.ofNat m ≤ Int.ofNat n) : m ≤ n := by
  cases Nat.lt_or_ge n m with
  | inr hg => exact hg
  | inl hl =>
    exfalso
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hl
    obtain ⟨k, hk⟩ := le_ex h
    -- n − m = −(c+1) and ofNat k
    have hc' : m = n + 1 + c := hc
    have : Int.ofNat k = -Int.ofNat (c + 1) := by rw [← hk, hc']; lib_int
    exact Int.noConfusion (this.trans (rfl : -Int.ofNat (c + 1) = Int.negSucc c))

end LibIntLe

#print axioms LibIntLe.le_trans'
#print axioms LibIntLe.le_antisymm'
#print axioms LibIntLe.le_total'
#print axioms LibIntLe.mul_le_mul_left'
#print axioms LibIntLe.lt_irrefl'
#print axioms LibIntLe.le_of_ofNat_le

#print axioms LibIntLe.le_mk
#print axioms LibIntLe.le_ex
#print axioms LibIntLe.le_refl'
#print axioms LibIntLe.ofNat_add_eq_zero
#print axioms LibIntLe.add_le_add'
#print axioms LibIntLe.add_le_add_left'
#print axioms LibIntLe.add_le_add_right'
#print axioms LibIntLe.neg_le_neg'
#print axioms LibIntLe.sub_nonneg_of_le
#print axioms LibIntLe.le_of_sub_nonneg
#print axioms LibIntLe.mul_nonneg'
#print axioms LibIntLe.mul_le_mul_right'
#print axioms LibIntLe.lt_iff_add_one
#print axioms LibIntLe.le_of_lt'
#print axioms LibIntLe.lt_of_le_of_lt'
#print axioms LibIntLe.lt_of_lt_of_le'
#print axioms LibIntLe.ofNat_le_of
