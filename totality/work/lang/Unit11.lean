/-
  lang/Unit11 — T51 / G4 (b1) at all n, tool for (sw2c): **the units of O = ℤ[(1 + √−11)/2] are ±1**:
  en (x, y) = x² + x y + 3 y² = 1 ⇒ (x, y) = (1, 0) or (−1, 0), from 4 en = (2x + y)² + 11 y² (Euc11.four_nrm).
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.Euc11

namespace Unit11

open Euc11 (en nrm)

theorem five_le_eleven : 5 ≤ 11 := Nat.le.intro (k := 6) rfl

/-- 4 = A² + 11 (b + 1)² is impossible. -/
theorem no_y (A b : Nat) (h : 4 * 1 = A * A + 11 * ((b + 1) * (b + 1))) : False := by
  have e : A * A + 11 * ((b + 1) * (b + 1)) = 11 + (A * A + 11 * (b * b + 2 * b)) := by lib_nat
  have l : 11 ≤ 4 := Nat.le.intro (h.trans e).symm
  exact Nat.not_succ_le_self 4 (Nat.le_trans five_le_eleven l)

/-- 4 = (2 n + 4)² + 0 is impossible. -/
theorem no_big (n : Nat) (h : 4 * 1 = (2 * n + 4) * (2 * n + 4) + 11 * (0 * 0)) : False := by
  have e : (2 * n + 4) * (2 * n + 4) + 11 * (0 * 0) = 5 + (4 * n * n + 16 * n + 11) := by lib_nat
  have l : 5 ≤ 4 := Nat.le.intro (h.trans e).symm
  exact Nat.not_succ_le_self 4 l

/-- **en z = 1 ⇒ z = ±1.** -/
theorem unit (z : Int × Int) (h : en z = 1) : z = (1, 0) ∨ z = (-1, 0) := by
  have hn : nrm z = 1 := Int.ofNat.inj ((Euc11.nrm_cast z).trans h)
  have f := Euc11.four_nrm z
  rw [hn] at f
  cases z with
  | mk x y =>
    have hy : y = 0 := by
      have f' : 4 * 1 = Int.natAbs (2 * x + y) * Int.natAbs (2 * x + y) + 11 * (Int.natAbs y * Int.natAbs y) := f
      cases Euc11.sgn y with
      | inl hp =>
        match hb : Int.natAbs y with
        | 0 => exact hp.trans (congrArg Int.ofNat hb)
        | b + 1 => rw [hb] at f'; exact (no_y _ b f').elim
      | inr hm =>
        match hb : Int.natAbs y with
        | 0 => exact hm.trans (congrArg (fun k : Nat => -Int.ofNat k) hb)
        | b + 1 => rw [hb] at f'; exact (no_y _ b f').elim
    subst hy
    cases x with
    | ofNat n =>
      have f' : 4 * 1 = (2 * n) * (2 * n) + 11 * (0 * 0) := f
      match n, f' with
      | 0, f' => exact (Nat.not_succ_le_zero 3 (Nat.le_of_eq f')).elim
      | 1, _ => exact Or.inl rfl
      | n + 2, f' =>
        have e : 2 * (n + 2) = 2 * n + 4 := by lib_nat
        rw [e] at f'
        exact (no_big n f').elim
    | negSucc n =>
      have f' : 4 * 1 = (2 * n + 2) * (2 * n + 2) + 11 * (0 * 0) := f
      match n, f' with
      | 0, _ => exact Or.inr rfl
      | n + 1, f' =>
        have e : 2 * (n + 1) + 2 = 2 * n + 4 := by lib_nat
        rw [e] at f'
        exact (no_big n f').elim

end Unit11

#print axioms Unit11.five_le_eleven
#print axioms Unit11.no_y
#print axioms Unit11.no_big
#print axioms Unit11.unit
