/-
  lib/PtXqX.lean — T46 shared library: the polynomial x^q − x, q = p^e, in characteristic p.
    derT_pwXq     (x^(p^(e+1)))' = 0
    derT_xqx      (x^q − x)' = −1   (q = p^(e+1))
    xqx_cert      0 · f + (−1) · f' = 1
    xqx_no_square x^q − x has no repeated linear factor
    root_xqx_iff  f(a) = 0 ↔ a^q = a   (as two implications)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FixSubring

namespace LibPtXqX
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibPtDer LibPtFactor LibPtXpX

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hc : castN K (k + 1) = K.zero)

include hc in
theorem derT_pwXq (e : Nat) : derT K (pw (polyR K) (Xp K) ((k + 1) ^ (e + 1))) = (polyR K).zero := by
  rw [show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, LibEuler.pw_mul_r]
  exact LibPtFrobDer.derT_frob K k hc _

include hc in
theorem derT_xqx (e : Nat) : derT K (xpx K ((k + 1) ^ (e + 1))) = (polyR K).neg (polyR K).one := by
  show derT K ((polyR K).add _ _) = _
  rw [derT_add, derT_neg, derT_pwXq K k hc e, derT_X]; lib_ring

include hc in
/-- **Square-free certificate for x^q − x.** -/
theorem xqx_cert (e : Nat) : (polyR K).add ((polyR K).mul (polyR K).zero (xpx K ((k + 1) ^ (e + 1))))
    ((polyR K).mul ((polyR K).neg (polyR K).one) (derT K (xpx K ((k + 1) ^ (e + 1))))) = (polyR K).one := by
  rw [derT_xqx K k hc e]; generalize xpx K ((k + 1) ^ (e + 1)) = f; lib_ring

include hc in
theorem xqx_no_square (h10 : K.one ≠ K.zero) (e : Nat) (a : R) (g : Pt K)
    (h : xpx K ((k + 1) ^ (e + 1)) = (polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g) : False :=
  LibPtSqfree.no_double_factor K h10 _ _ _ (xqx_cert K k hc e) a g h

theorem root_of_fix (e : Nat) (a : R) (h : LibFixSubring.Fix K k e a) : evP K a (xpx K ((k + 1) ^ e)) = K.zero := by
  rw [evP_xpx, h]; generalize a = u; lib_ring

theorem fix_of_root (e : Nat) (a : R) (h : evP K a (xpx K ((k + 1) ^ e)) = K.zero) : LibFixSubring.Fix K k e a := by
  rw [evP_xpx] at h
  show pw K a ((k + 1) ^ e) = a
  have : pw K a ((k + 1) ^ e) = K.add (K.add (pw K a ((k + 1) ^ e)) (K.neg a)) a := by
    generalize pw K a ((k + 1) ^ e) = u; lib_ring
  rw [this, h]; lib_ring

end LibPtXqX

#print axioms LibPtXqX.derT_pwXq
#print axioms LibPtXqX.derT_xqx
#print axioms LibPtXqX.xqx_cert
#print axioms LibPtXqX.xqx_no_square
#print axioms LibPtXqX.root_of_fix
#print axioms LibPtXqX.fix_of_root
