/-
  lib/UnitGen.lean — T46 shared library (G2324, for agent1 T51/G4 (lang/Unit11 for every d) and T48): the units of
  ℤ[(1+√−d)/2] for d = 4K − 1 ≥ 7 are ±1.  For K ≥ 2 and integers x, y:
      x² + xy + K·y² = 1  ⇒  y = 0 ∧ (x = 1 ∨ x = −1)
  (4(x² + xy + Ky²) + y² = (2x + y)² + 4K·y² and 4K·y² > 4 + y² for y ≠ 0.)
    unit_gen     the statement with K = k + 2
    sq_one       x·x = 1 ⇒ x = 1 ∨ x = −1
  Lean 4 core only, proofs by hand (lib_nat_le), no axioms.
-/
import lib.NormPiA
import lib.NatLe

namespace LibUnitGen
open LibInt LibNormPiA

theorem big (k s : Nat) : 4 + (s + 1) + 1 ≤ 4 * (k + 2) * (s + 1) := by lib_nat_le

theorem nat_y (k s M : Nat) (h : M * M + 4 * (k + 2) * (s + 1) = 4 + (s + 1)) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (4 + (s + 1)))
    (Nat.le_trans (big k s) (Nat.le_trans (Nat.le_add_left _ (M * M)) (Nat.le_of_eq h))))

theorem nat_one : ∀ X : Nat, X * X = 1 → X = 1
  | 0, h => Nat.noConfusion h
  | 1, _ => rfl
  | k + 2, h => absurd (Nat.le_trans (show 4 ≤ (k + 2) * (k + 2) by lib_nat_le) (Nat.le_of_eq h)) (by decide)

theorem sq_one (x : Int) (h : x * x = 1) : x = 1 ∨ x = -1 := by
  rw [sq_natAbs x] at h
  have h1 := nat_one _ (Int.ofNat.inj h)
  cases x with
  | ofNat n => exact Or.inl (by show Int.ofNat n = Int.ofNat 1; rw [show n = 1 from h1])
  | negSucc n =>
    refine Or.inr ?_
    have hn : n + 1 = 1 := h1
    have hn0 : n = 0 := Nat.succ.inj hn
    rw [hn0]; rfl

/-- **Units of ℤ[(1+√−d)/2], d = 4K − 1 ≥ 7, are ±1.** -/
theorem unit_gen (k : Nat) (x y : Int) (h : x * x + x * y + ((k + 2 : Nat) : Int) * (y * y) = 1) :
    y = 0 ∧ (x = 1 ∨ x = -1) := by
  cases y with
  | ofNat n =>
    cases n with
    | zero =>
      refine ⟨rfl, sq_one x ?_⟩
      have e : x * x = x * x + x * Int.ofNat 0 + ((k + 2 : Nat) : Int) * (Int.ofNat 0 * Int.ofNat 0) := by
        show _ = _ + x * 0 + _ * (0 * 0); lib_int
      exact e.trans h
    | succ n =>
      have e : (2 * x + Int.ofNat (n + 1)) * (2 * x + Int.ofNat (n + 1))
          + 4 * ((k + 2 : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1))
          = 4 * (x * x + x * Int.ofNat (n + 1) + ((k + 2 : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1)))
            + Int.ofNat (n + 1) * Int.ofNat (n + 1) := by lib_int
      rw [h, sq_natAbs (2 * x + Int.ofNat (n + 1))] at e
      have e3 := Int.ofNat.inj e
      have e2 : (n + 1) * (n + 1) = (n * n + n + n) + 1 := by lib_nat
      rw [e2] at e3
      exact absurd (nat_y k _ _ (by rw [e3])) id
  | negSucc n =>
    have en : Int.negSucc n = -Int.ofNat (n + 1) := rfl
    have e : (2 * x + Int.negSucc n) * (2 * x + Int.negSucc n)
        + 4 * ((k + 2 : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1))
        = 4 * (x * x + x * Int.negSucc n + ((k + 2 : Nat) : Int) * (Int.negSucc n * Int.negSucc n))
          + Int.ofNat (n + 1) * Int.ofNat (n + 1) := by rw [en]; lib_int
    rw [h, sq_natAbs (2 * x + Int.negSucc n)] at e
    have e3 := Int.ofNat.inj e
    have e2 : (n + 1) * (n + 1) = (n * n + n + n) + 1 := by lib_nat
    rw [e2] at e3
    exact absurd (nat_y k _ _ (by rw [e3])) id

end LibUnitGen

#print axioms LibUnitGen.sq_one
#print axioms LibUnitGen.unit_gen

#print axioms LibUnitGen.big
#print axioms LibUnitGen.nat_y
#print axioms LibUnitGen.nat_one
