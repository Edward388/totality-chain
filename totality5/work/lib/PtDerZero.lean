/-
  lib/PtDerZero.lean — T46 shared library: a polynomial with zero derivative in characteristic p (no zero
  divisors, 1 ≠ 0) has only coefficients at multiples of p.
    cf_derT           coefficient j of f' is (j + 1) · a_(j+1)
    castN_off         castN (p i + r + 1) = castN (r + 1) ≠ 0 for r < p − 1
    der_zero_off      f' = 0 ⇒ a_(p i + r + 1) = 0 for r < p − 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtSpread

namespace LibPtDerZero
open DetChain LibRing LibPoly LibSylvRes LibPolyCRing LibPtDer LibPolyDer

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem cf_derT (f : Pt K) (j : Nat) : cf K (derT K f).1 j = K.mul (castN K (j + 1)) (cf K f.1 (j + 1)) := by
  show cf K (emb K (der K f.1)).1 j = _
  rw [val_emb, LibDerMul.cf_der]

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hp hc in
theorem castN_off (h10 : K.one ≠ K.zero) (i r : Nat) (hr : r < k) : castN K ((k + 1) * i + r + 1) ≠ K.zero := by
  rw [show (k + 1) * i + r + 1 = (k + 1) * i + (r + 1) by lib_nat, LibBinom.castN_add, LibFrob.castN_mul, hc]
  have h := LibCastNChar.castN_ne K k hc hp h10 (r + 1) (Nat.zero_lt_succ r) (Nat.succ_lt_succ hr)
  intro e; apply h
  rw [← e]; generalize castN K i = u; generalize castN K (r + 1) = v; lib_ring

include hp hc in
/-- **f' = 0 ⇒ the coefficients off multiples of p vanish.** -/
theorem der_zero_off (hK : NoZD K) (h10 : K.one ≠ K.zero) (f : Pt K) (h : derT K f = (polyR K).zero)
    (i r : Nat) (hr : r < k) : cf K f.1 ((k + 1) * i + r + 1) = K.zero := by
  have e := cf_derT K f ((k + 1) * i + r)
  rw [h] at e
  cases hK _ _ e.symm with
  | inl h1 => exact absurd h1 (castN_off K k hp hc h10 i r hr)
  | inr h2 => exact h2

end LibPtDerZero

#print axioms LibPtDerZero.cf_derT
#print axioms LibPtDerZero.castN_off
#print axioms LibPtDerZero.der_zero_off
