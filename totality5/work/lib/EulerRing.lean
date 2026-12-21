/-
  lib/EulerRing.lean — T46 shared library: the sign in Euler's criterion inside a ring of characteristic p
  without zero divisors.
    sq_one          x² = 1 ⇒ x = 1 ∨ x = −1
    euler_sign      a ≠ 0, a^(2m+1) = a ⇒ a^m = 1 ∨ a^m = −1
    euler_castN     p = 2m + 1, 0 < i < p ⇒ i^m = ±1 in R
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WilsonRing

namespace LibEulerRing
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem sq_one (hK : NoZD K) (x : R) (h : K.mul x x = K.one) : x = K.one ∨ x = K.neg K.one := by
  have h0 : K.mul (K.add x (K.neg K.one)) (K.add x K.one) = K.zero := by
    have : K.mul (K.add x (K.neg K.one)) (K.add x K.one) = K.add (K.mul x x) (K.neg K.one) := by lib_ring
    rw [this, h]; lib_ring
  cases hK _ _ h0 with
  | inl h1 =>
    refine Or.inl ?_
    have : x = K.add (K.add x (K.neg K.one)) K.one := by lib_ring
    rw [this, h1]; lib_ring
  | inr h2 =>
    refine Or.inr ?_
    have : x = K.add (K.add x K.one) (K.neg K.one) := by lib_ring
    rw [this, h2]; lib_ring

/-- **Euler's criterion, sign part:** a ≠ 0, a^(2m+1) = a ⇒ a^m = ±1. -/
theorem euler_sign (hK : NoZD K) (m : Nat) (a : R) (ha : a ≠ K.zero) (h : pw K a (m + m + 1) = a) :
    pw K a m = K.one ∨ pw K a m = K.neg K.one := by
  have h1 := LibFermatRing.fermat_fix K hK (m + m) a ha h
  rw [LibEuler.pw_add_r] at h1
  exact sq_one K hK _ h1

/-- For p = 2m + 1: 0 < i < p ⇒ i^m = ±1. -/
theorem euler_castN (m : Nat) (hp : LibZp.Prime1 (m + m)) (hc : castN K (m + m + 1) = K.zero) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) (i : Nat) (h0 : 0 < i) (hi : i < m + m + 1) :
    pw K (castN K i) m = K.one ∨ pw K (castN K i) m = K.neg K.one :=
  euler_sign K hK m _ (LibCastNChar.castN_ne K (m + m) hc hp h10 i h0 hi) (LibFrobCastZ.castN_frob K (m + m) hp hc i)

end LibEulerRing

#print axioms LibEulerRing.sq_one
#print axioms LibEulerRing.euler_sign
#print axioms LibEulerRing.euler_castN
