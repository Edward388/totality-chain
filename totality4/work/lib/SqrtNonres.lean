/-
  lib/SqrtNonres.lean — T46 shared library: a square root of a non-residue is negated by the Frobenius.
  For p = 2m + 1 (characteristic p), r² = D and D^m = −1:
    sqrt_anti   r^p = −r
    sqrt_fix2   r^(p²) = r       (r lies in F_(p²))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadNonres

namespace LibSqrtNonres
open DetChain LibRing

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

theorem pw_two (r : R) : pw K r 2 = K.mul r r := by
  show K.mul (K.mul K.one r) r = K.mul r r; lib_ring

/-- **r² = D, D^m = −1 ⇒ r^(2m+1) = −r.** -/
theorem sqrt_anti (m : Nat) (hk : k = 2 * m) (r D : R) (hr : K.mul r r = D) (hD : pw K D m = K.neg K.one) :
    pw K r (k + 1) = K.neg r := by
  rw [hk]
  show K.mul (pw K r (2 * m)) r = K.neg r
  rw [LibEuler.pw_mul_r, pw_two, hr, hD]; lib_ring

include hp hc in
theorem sqrt_fix2 (m : Nat) (hk : k = 2 * m) (r D : R) (hr : K.mul r r = D) (hD : pw K D m = K.neg K.one) :
    pw K (pw K r (k + 1)) (k + 1) = r := by
  rw [sqrt_anti K k m hk r D hr hD, LibPtFrob.frob_neg K k hp hc, sqrt_anti K k m hk r D hr hD]; lib_ring

end LibSqrtNonres

#print axioms LibSqrtNonres.pw_two
#print axioms LibSqrtNonres.sqrt_anti
#print axioms LibSqrtNonres.sqrt_fix2
