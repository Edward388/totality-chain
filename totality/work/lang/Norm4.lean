/-
  lang/Norm4 — T51 / G4 (b1) at all n, (sw3) tool: **the elements of norm 4 in O = ℤ[θ] are ±2**, from
  4 · 4 = (2x + y)² + 11 y² (Euc11.four_nrm): y = 0 and 2x = ±4.
    sq16    16 = A² + 11 B² ⇒ A = 4 ∧ B = 0
    abs_four, abs_zero   natAbs w = 4 ⇒ w = ±4;  natAbs w = 0 ⇒ w = 0
    norm4   N z = 4 ⇒ z = (2, 0) ∨ z = (−2, 0)
  Lean 4 core only, proofs by hand (lib_nat, lib_int), no axioms.
-/
import lang.Norm3

namespace Norm4

open Euc11 (en nrm)
open Norm3 (lt_ne half)

theorem sq16 (A B : Nat) (h : 4 * 4 = A * A + 11 * (B * B)) : A = 4 ∧ B = 0 := by
  match B, h with
  | 0, h =>
    match A, h with
    | 0, h => exact (lt_ne h.symm (Nat.le.intro (k := 15) rfl)).elim
    | 1, h => exact (lt_ne h.symm (Nat.le.intro (k := 14) rfl)).elim
    | 2, h => exact (lt_ne h.symm (Nat.le.intro (k := 11) rfl)).elim
    | 3, h => exact (lt_ne h.symm (Nat.le.intro (k := 6) rfl)).elim
    | 4, _ => exact ⟨rfl, rfl⟩
    | A + 5, h =>
      have e : (A + 5) * (A + 5) + 11 * (0 * 0) = (A * A + 10 * A + 8) + 17 := by lib_nat
      rw [e] at h
      exact (lt_ne h (Nat.le_add_left 17 _)).elim
  | 1, h =>
    match A, h with
    | 0, h => exact (lt_ne h.symm (Nat.le.intro (k := 4) rfl)).elim
    | 1, h => exact (lt_ne h.symm (Nat.le.intro (k := 3) rfl)).elim
    | 2, h => exact (lt_ne h.symm (Nat.le.intro (k := 0) rfl)).elim
    | A + 3, h =>
      have e : (A + 3) * (A + 3) + 11 * (1 * 1) = (A * A + 6 * A + 3) + 17 := by lib_nat
      rw [e] at h
      exact (lt_ne h (Nat.le_add_left 17 _)).elim
  | B + 2, h =>
    have e : A * A + 11 * ((B + 2) * (B + 2)) = (A * A + 11 * (B * B) + 44 * B + 27) + 17 := by lib_nat
    rw [e] at h
    exact (lt_ne h (Nat.le_add_left 17 _)).elim

theorem abs_four (w : Int) (h : Int.natAbs w = 4) : w = 4 ∨ w = -4 := by
  cases Euc11.sgn w with
  | inl hp => exact Or.inl (hp.trans (congrArg Int.ofNat h))
  | inr hm => exact Or.inr (hm.trans (congrArg (fun k : Nat => -Int.ofNat k) h))

theorem abs_zero (w : Int) (h : Int.natAbs w = 0) : w = 0 := by
  cases Euc11.sgn w with
  | inl hp => exact hp.trans (congrArg Int.ofNat h)
  | inr hm => exact hm.trans (congrArg (fun k : Nat => -Int.ofNat k) h)

theorem norm4 (z : Int × Int) (h : en z = 4) : z = (2, 0) ∨ z = (-2, 0) := by
  have hn : nrm z = 4 := Int.ofNat.inj ((Euc11.nrm_cast z).trans h)
  have f := Euc11.four_nrm z
  rw [hn] at f
  cases z with
  | mk x y =>
    have f' : 4 * 4 = Int.natAbs (2 * x + y) * Int.natAbs (2 * x + y) + 11 * (Int.natAbs y * Int.natAbs y) := f
    match sq16 _ _ f' with
    | ⟨hA, hB⟩ =>
      have hy := abs_zero y hB
      cases abs_four (2 * x + y) hA with
      | inl hs =>
        have hx := half x y 4 2 hs (by rw [hy]; lib_int)
        rw [hx, hy]; exact Or.inl rfl
      | inr hs =>
        have hx := half x y (-4) (-2) hs (by rw [hy]; lib_int)
        rw [hx, hy]; exact Or.inr rfl

end Norm4

#print axioms Norm4.sq16
#print axioms Norm4.abs_four
#print axioms Norm4.abs_zero
#print axioms Norm4.norm4
