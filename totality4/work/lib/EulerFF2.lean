/-
  lib/EulerFF2.lean — T46 shared library, cycle 249: non-residues, inverses and signs in a general finite field.

  finite field data (LibFFSum), q − 1 = n + 1 = 2h:
    nonres_ff     ∃ g ≠ 0, g^h ≠ 1                      (FFSum.exists_nontriv, 0 < h < 2h)
    nonsq_ff      ∃ g, ∀ y, y² ≠ g                      (EulerFF.euler_sq)
    inv_ff        x ≠ 0 ⇒ x · x^n = 1
    neg_ne_one    −1 ≠ 1                                (otherwise g^h = ±1 = 1)
    iv x = x^n    iv_mul (x ≠ 0 ⇒ iv x · x = 1), iv_zero (n ≥ 1), iv_hom (iv (xy) = iv x · iv y)   (cycle 251)
  (together with EulerFF, fills all of the fields inv, euler_pm, euler_sq, euler_hard, ne_pm, nonres of agent1 lang/FinField.FF.)
  Lean 4 core only, no axioms.
-/
import lib.EulerFF

namespace LibEulerFF2
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hn in
theorem nonres_ff : ∃ g, g ≠ K.zero ∧ pw K g h ≠ K.one := by
  apply exists_nontriv K hK els hd hall n hlen hfer h10 h
  cases h with
  | zero => exact Nat.noConfusion hn
  | succ d =>
    rw [hn, LibMod.md_of_lt (show 0 < 2 * (d + 1) by
        rw [show 2 * (d + 1) = (2 * d + 1) + 1 by lib_nat]; exact Nat.zero_lt_succ _)
      (show d + 1 < 2 * (d + 1) by
        show d + 1 + 1 ≤ 2 * (d + 1)
        rw [show 2 * (d + 1) = (d + 1 + 1) + d by lib_nat]; exact Nat.le_add_right _ _)]
    exact Nat.zero_lt_succ d

include hK h10 hd hall hlen hfer hn in
theorem nonsq_ff : ∃ g, ∀ y, K.mul y y ≠ g := by
  obtain ⟨g, hg0, hg⟩ := nonres_ff K hK h10 els hd hall n hlen hfer h hn
  refine ⟨g, fun y e => hg ?_⟩
  have hy : y ≠ K.zero := fun e0 => hg0 (by rw [← e, e0]; lib_ring)
  rw [← e]; exact LibEulerFF.euler_sq K n hfer h hn y hy

include hfer in
theorem inv_ff (x : R) (hx : x ≠ K.zero) : K.mul x (pw K x n) = K.one := by
  rw [K.mul_comm]; exact hfer x hx

include hK h10 hd hall hlen hfer hn in
theorem neg_ne_one : K.neg K.one ≠ K.one := fun e => by
  obtain ⟨g, hg0, hg⟩ := nonres_ff K hK h10 els hd hall n hlen hfer h hn
  cases LibEulerFF.euler_pm K hK h10 n hfer h hn g hg0 with
  | inl e1 => exact hg e1
  | inr e2 => exact hg (e2.trans e)

/-- The inverse function x ↦ x^n (= x^(q−2)). -/
def iv (x : R) : R := pw K x n

include hfer in
theorem iv_mul (x : R) (hx : x ≠ K.zero) : K.mul (iv K n x) x = K.one := hfer x hx

omit [DecidableEq R] in
theorem iv_zero (m : Nat) : iv K (m + 1) K.zero = K.zero := by
  show K.mul (pw K K.zero m) K.zero = K.zero; lib_ring

omit [DecidableEq R] in
theorem iv_hom (x y : R) : iv K n (K.mul x y) = K.mul (iv K n x) (iv K n y) := LibCentralBinom2.pw_mul K x y n

end LibEulerFF2

#print axioms LibEulerFF2.nonres_ff
#print axioms LibEulerFF2.nonsq_ff
#print axioms LibEulerFF2.inv_ff
#print axioms LibEulerFF2.neg_ne_one
#print axioms LibEulerFF2.iv_mul
#print axioms LibEulerFF2.iv_zero
#print axioms LibEulerFF2.iv_hom
