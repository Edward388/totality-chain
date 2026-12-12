/-
  lang/Norm3 — T51 / G4 (b1) at all n, tool for (sw2b): **the elements of norm 3 in O = ℤ[(1 + √−11)/2] are
  (0, 1), (0, −1), (−1, 1), (1, −1)** (i.e. ±θ, ±θ̄), from 4 · 3 = (2x + y)² + 11 y² (Euc11.four_nrm).
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Euc11

namespace Norm3

open Euc11 (en nrm)

/-- 2 z = 0 ⇒ z = 0 on ℤ. -/
theorem two_zero (z : Int) (h : 2 * z = 0) : z = 0 := by
  cases z with
  | ofNat n =>
    match n, h with
    | 0, _ => rfl
    | n + 1, h =>
      have e : (2 : Int) * Int.ofNat (n + 1) = Int.ofNat ((2 * n + 1) + 1) := rfl
      rw [e] at h
      exact (Nat.not_succ_le_zero (2 * n + 1) (Nat.le_of_eq (Int.ofNat.inj h))).elim
  | negSucc n =>
    have e : (2 : Int) * Int.negSucc n = Int.negSucc (2 * n + 1) := rfl
    rw [e] at h
    exact (Int.noConfusion h : False).elim

/-- 2 x + y = s with y, s known ⇒ x = t whenever s − y = 2 t. -/
theorem half (x y s t : Int) (hs : 2 * x + y = s) (hst : s - y - 2 * t = 0) : x = t := by
  have h : 2 * (x - t) = 0 :=
    calc 2 * (x - t) = (2 * x + y) - y - 2 * t := by lib_int
      _ = s - y - 2 * t := by rw [hs]
      _ = 0 := hst
  have h0 := two_zero _ h
  calc x = (x - t) + t := by lib_int
    _ = 0 + t := by rw [h0]
    _ = t := by lib_int

theorem lt_ne {a b : Nat} (h : a = b) (hl : a + 1 ≤ b) : False :=
  Nat.not_succ_le_self a (Nat.le_trans hl (Nat.le_of_eq h.symm))

/-- natAbs w = 1 ⇒ w = 1 ∨ w = −1. -/
theorem abs_one (w : Int) (h : Int.natAbs w = 1) : w = 1 ∨ w = -1 := by
  cases Euc11.sgn w with
  | inl hp => exact Or.inl (hp.trans (congrArg Int.ofNat h))
  | inr hm => exact Or.inr (hm.trans (congrArg (fun k : Nat => -Int.ofNat k) h))

/-- 12 = A² + 11 B² ⇒ A = 1 ∧ B = 1. -/
theorem sq12 (A B : Nat) (h : 4 * 3 = A * A + 11 * (B * B)) : A = 1 ∧ B = 1 := by
  match B, h with
  | 0, h =>
    match A, h with
    | 0, h => exact (lt_ne h.symm (Nat.le.intro (k := 11) rfl)).elim
    | 1, h => exact (lt_ne h.symm (Nat.le.intro (k := 10) rfl)).elim
    | 2, h => exact (lt_ne h.symm (Nat.le.intro (k := 7) rfl)).elim
    | 3, h => exact (lt_ne h.symm (Nat.le.intro (k := 2) rfl)).elim
    | A + 4, h =>
      have e : (A + 4) * (A + 4) + 11 * (0 * 0) = (A * A + 8 * A + 3) + 13 := by lib_nat
      rw [e] at h
      exact (lt_ne h (Nat.le_add_left 13 _)).elim
  | 1, h =>
    match A, h with
    | 0, h => exact (lt_ne h.symm (Nat.le.intro (k := 0) rfl)).elim
    | 1, _ => exact ⟨rfl, rfl⟩
    | A + 2, h =>
      have e : (A + 2) * (A + 2) + 11 * (1 * 1) = (A * A + 4 * A + 2) + 13 := by lib_nat
      rw [e] at h
      exact (lt_ne h (Nat.le_add_left 13 _)).elim
  | B + 2, h =>
    have e : A * A + 11 * ((B + 2) * (B + 2)) = (A * A + 11 * (B * B) + 44 * B + 31) + 13 := by lib_nat
    rw [e] at h
    exact (lt_ne h (Nat.le_add_left 13 _)).elim

/-- **N z = 3 ⇒ z ∈ {(0, 1), (0, −1), (−1, 1), (1, −1)}.** -/
theorem norm3 (z : Int × Int) (h : en z = 3) :
    z = (0, 1) ∨ z = (0, -1) ∨ z = (-1, 1) ∨ z = (1, -1) := by
  have hn : nrm z = 3 := Int.ofNat.inj ((Euc11.nrm_cast z).trans h)
  have f := Euc11.four_nrm z
  rw [hn] at f
  cases z with
  | mk x y =>
    have f' : 4 * 3 = Int.natAbs (2 * x + y) * Int.natAbs (2 * x + y) + 11 * (Int.natAbs y * Int.natAbs y) := f
    match sq12 _ _ f' with
    | ⟨hA, hB⟩ =>
      cases abs_one y hB with
      | inl hy =>
        cases abs_one (2 * x + y) hA with
        | inl hs =>
          have hx := half x y 1 0 hs (by rw [hy]; lib_int)
          rw [hx, hy]; exact Or.inl rfl
        | inr hs =>
          have hx := half x y (-1) (-1) hs (by rw [hy]; lib_int)
          rw [hx, hy]; exact Or.inr (Or.inr (Or.inl rfl))
      | inr hy =>
        cases abs_one (2 * x + y) hA with
        | inl hs =>
          have hx := half x y 1 1 hs (by rw [hy]; lib_int)
          rw [hx, hy]; exact Or.inr (Or.inr (Or.inr rfl))
        | inr hs =>
          have hx := half x y (-1) 0 hs (by rw [hy]; lib_int)
          rw [hx, hy]; exact Or.inr (Or.inl rfl)

end Norm3

#print axioms Norm3.two_zero
#print axioms Norm3.half
#print axioms Norm3.lt_ne
#print axioms Norm3.abs_one
#print axioms Norm3.sq12
#print axioms Norm3.norm3
