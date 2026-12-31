/-
  lib/NormSmall.lean — T46 shared library (G2327, for agent1 T51/G4 (HermMin: values 1, 2 of norm forms) and T48):
  small norms in ℤ[(1+√−d)/2], d = 4K − 1, are rational.  For m < K and integers x, y:
      x² + xy + K·y² = m  ⇒  y = 0 ∧ x² = m
  (4(x² + xy + Ky²) + y² = (2x + y)² + 4K·y², and 4K·y² > 4m + y² for y ≠ 0.)
    norm_small    the statement with K = m + 1 + k
    norm_ne_two   x² + xy + Ky² ≠ 2 for K ≥ 3 (d ≥ 11: 2 is inert)
  Lean 4 core only, proofs by hand (lib_nat_le), no axioms.
-/
import lib.UnitGen

namespace LibNormSmall
open LibInt LibNormPiA

theorem big (m k s : Nat) : 4 * m + (s + 1) + 1 ≤ 4 * (m + 1 + k) * (s + 1) := by lib_nat_le

theorem nat_y (m k s M : Nat) (h : M * M + 4 * (m + 1 + k) * (s + 1) = 4 * m + (s + 1)) : False :=
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (4 * m + (s + 1)))
    (Nat.le_trans (big m k s) (Nat.le_trans (Nat.le_add_left _ (M * M)) (Nat.le_of_eq h))))

/-- **Norms below K are attained only at y = 0.** -/
theorem norm_small (m k : Nat) (x y : Int) (h : x * x + x * y + ((m + 1 + k : Nat) : Int) * (y * y) = (m : Int)) :
    y = 0 ∧ x * x = (m : Int) := by
  cases y with
  | ofNat n =>
    cases n with
    | zero =>
      refine ⟨rfl, ?_⟩
      have e : x * x = x * x + x * Int.ofNat 0 + ((m + 1 + k : Nat) : Int) * (Int.ofNat 0 * Int.ofNat 0) := by
        show _ = _ + x * 0 + _ * (0 * 0); lib_int
      exact e.trans h
    | succ n =>
      have e : (2 * x + Int.ofNat (n + 1)) * (2 * x + Int.ofNat (n + 1))
          + 4 * ((m + 1 + k : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1))
          = 4 * (x * x + x * Int.ofNat (n + 1) + ((m + 1 + k : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1)))
            + Int.ofNat (n + 1) * Int.ofNat (n + 1) := by lib_int
      rw [h, sq_natAbs (2 * x + Int.ofNat (n + 1))] at e
      have e3 := Int.ofNat.inj e
      have e2 : (n + 1) * (n + 1) = (n * n + n + n) + 1 := by lib_nat
      rw [e2] at e3
      exact absurd (nat_y m k _ _ e3) id
  | negSucc n =>
    have en : Int.negSucc n = -Int.ofNat (n + 1) := rfl
    have e : (2 * x + Int.negSucc n) * (2 * x + Int.negSucc n)
        + 4 * ((m + 1 + k : Nat) : Int) * (Int.ofNat (n + 1) * Int.ofNat (n + 1))
        = 4 * (x * x + x * Int.negSucc n + ((m + 1 + k : Nat) : Int) * (Int.negSucc n * Int.negSucc n))
          + Int.ofNat (n + 1) * Int.ofNat (n + 1) := by rw [en]; lib_int
    rw [h, sq_natAbs (2 * x + Int.negSucc n)] at e
    have e3 := Int.ofNat.inj e
    have e2 : (n + 1) * (n + 1) = (n * n + n + n) + 1 := by lib_nat
    rw [e2] at e3
    exact absurd (nat_y m k _ _ e3) id

theorem nat_two : ∀ X : Nat, X * X = 2 → False
  | 0, h => Nat.noConfusion h
  | 1, h => Nat.noConfusion (Nat.succ.inj h)
  | k + 2, h => absurd (Nat.le_trans (show 4 ≤ (k + 2) * (k + 2) by lib_nat_le) (Nat.le_of_eq h)) (by decide)

/-- **2 is not a norm for d ≥ 11** (K = 3 + k). -/
theorem norm_ne_two (k : Nat) (x y : Int) : x * x + x * y + ((2 + 1 + k : Nat) : Int) * (y * y) ≠ 2 := fun h => by
  have ⟨_, hx⟩ := norm_small 2 k x y h
  rw [sq_natAbs x] at hx
  exact nat_two _ (Int.ofNat.inj hx)

end LibNormSmall

#print axioms LibNormSmall.norm_small
#print axioms LibNormSmall.norm_ne_two

#print axioms LibNormSmall.big
#print axioms LibNormSmall.nat_y
#print axioms LibNormSmall.nat_two
