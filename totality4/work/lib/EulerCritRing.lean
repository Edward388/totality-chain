/-
  lib/EulerCritRing.lean — T46 shared library: Euler's criterion inside a ring R of characteristic p = 2m + 1 without
  zero divisors (1 ≠ 0).
    euler_sq        a^m = 1 ⇒ a = i² for some 1 ≤ i ≤ m        (any a ∈ R)
    sq_euler        x^p = x, x² = a, a ≠ 0 ⇒ a^m = 1
    one_ne_neg_one  1 ≠ −1   (p ≥ 3)
    euler_nonsq     a^m = −1 ⇒ a ≠ x² for every x in the prime field
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtSqSplit

namespace LibEulerCritRing
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibWilsonRing LibPtSqSplit

variable {R : Type} [DecidableEq R] (K : CRing R) (m : Nat) (hp : LibZp.Prime1 (m + m))
  (hc : castN K (m + m + 1) = K.zero)

include hp hc in
/-- **Euler's criterion:** a^m = 1 ⇒ a is the square of some 1 ≤ i ≤ m. -/
theorem euler_sq (hK : NoZD K) (h10 : K.one ≠ K.zero) (a : R) (h : pw K a m = K.one) :
    ∃ i, 0 < i ∧ i ≤ m ∧ a = K.mul (castN K i) (castN K i) := by
  cases LibPtFpFix.mem_or a (sql K m) with
  | inl hm => exact mem_sql K m a hm
  | inr hn =>
    apply absurd _ (LibPtLagrange.evP_prodLin_ne K hK h10 a (sql K m) hn)
    rw [← sq_split K m hp hc hK h10, evP_xm1, h]; lib_ring

omit [DecidableEq R] in
/-- A square of a prime-field element: x^p = x, x² = a ≠ 0 ⇒ a^m = 1. -/
theorem sq_euler (hK : NoZD K) (x a : R) (hx : pw K x (m + m + 1) = x) (ha : a ≠ K.zero) (h : K.mul x x = a) :
    pw K a m = K.one := by
  have hx0 : x ≠ K.zero := fun h0 => ha (by rw [← h, h0]; lib_ring)
  rw [← h, LibEuler.mul_pw_r, ← LibEuler.pw_add_r]
  exact LibFermatRing.fermat_fix K hK (m + m) x hx0 hx

omit [DecidableEq R] in
include hp hc in
theorem one_ne_neg_one (h10 : K.one ≠ K.zero) : K.one ≠ K.neg K.one := by
  intro h
  obtain ⟨m', hm⟩ := m_pos K m hc h10
  have h2 : 2 < m + m + 1 := by
    rw [hm]; exact Nat.le.intro (show 3 + (m' + m') = m' + 1 + (m' + 1) + 1 by lib_nat)
  apply LibCastNChar.castN_ne K (m + m) hc hp h10 2 (Nat.zero_lt_succ 1) h2
  show K.add K.one (K.add K.one K.zero) = K.zero
  have e : K.add K.one K.one = K.add K.one (K.neg K.one) := by rw [← h]
  have : K.add K.one (K.add K.one K.zero) = K.add K.one K.one := by lib_ring
  rw [this, e]; lib_ring

omit [DecidableEq R] in
include hp hc in
/-- **Non-residues:** a^m = −1 ⇒ a is not the square of a prime-field element. -/
theorem euler_nonsq (hK : NoZD K) (h10 : K.one ≠ K.zero) (a : R) (h : pw K a m = K.neg K.one)
    (x : R) (hx : pw K x (m + m + 1) = x) (hsq : K.mul x x = a) : False := by
  have ha : a ≠ K.zero := fun h0 => by
    obtain ⟨m', hm⟩ := m_pos K m hc h10
    rw [h0, hm] at h
    apply h10
    have e : K.one = K.neg (K.neg K.one) := by lib_ring
    rw [e, ← h]
    show K.neg (K.mul (pw K K.zero m') K.zero) = K.zero
    generalize pw K K.zero m' = u; lib_ring
  exact one_ne_neg_one K m hp hc h10 ((sq_euler K m hK x a hx ha hsq).symm.trans h)

end LibEulerCritRing

#print axioms LibEulerCritRing.euler_sq
#print axioms LibEulerCritRing.sq_euler
#print axioms LibEulerCritRing.one_ne_neg_one
#print axioms LibEulerCritRing.euler_nonsq
