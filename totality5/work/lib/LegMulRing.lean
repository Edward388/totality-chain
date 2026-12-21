/-
  lib/LegMulRing.lean — T46 shared library: multiplicativity of the Euler character inside a ring R of
  characteristic p = 2m + 1 without zero divisors (1 ≠ 0).
    euler_mul        (ab)^m = a^m b^m
    nonres_mul       a^m = −1, b^m = −1 ⇒ (ab)^m = 1, so ab = i² for some 1 ≤ i ≤ m
    res_nonres_mul   a^m = 1, b^m = −1 ⇒ (ab)^m = −1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NegOneSq

namespace LibLegMulRing
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem euler_mul (m : Nat) (a b : R) : pw K (K.mul a b) m = K.mul (pw K a m) (pw K b m) := LibEuler.mul_pw_r K a b m

theorem nonres_pow (m : Nat) (a b : R) (ha : pw K a m = K.neg K.one) (hb : pw K b m = K.neg K.one) :
    pw K (K.mul a b) m = K.one := by
  rw [euler_mul, ha, hb]; lib_ring

theorem res_nonres_mul (m : Nat) (a b : R) (ha : pw K a m = K.one) (hb : pw K b m = K.neg K.one) :
    pw K (K.mul a b) m = K.neg K.one := by
  rw [euler_mul, ha, hb]; lib_ring

/-- **Two non-residues multiply to a residue.** -/
theorem nonres_mul [DecidableEq R] (m : Nat) (hp : LibZp.Prime1 (m + m)) (hc : castN K (m + m + 1) = K.zero)
    (hK : NoZD K) (h10 : K.one ≠ K.zero) (a b : R) (ha : pw K a m = K.neg K.one) (hb : pw K b m = K.neg K.one) :
    ∃ i, 0 < i ∧ i ≤ m ∧ K.mul a b = K.mul (castN K i) (castN K i) :=
  LibEulerCritRing.euler_sq K m hp hc hK h10 _ (nonres_pow K m a b ha hb)

end LibLegMulRing

#print axioms LibLegMulRing.euler_mul
#print axioms LibLegMulRing.nonres_pow
#print axioms LibLegMulRing.res_nonres_mul
#print axioms LibLegMulRing.nonres_mul
