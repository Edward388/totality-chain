/-
  lib/ChiShift.lean — T46 shared library, cycle 378 (G53): correlation of shifted quadratic characters.

  Finite field data, q − 1 = n + 1 = 2h, integer-valued χ, 2 invertible:
    chi_one     χ(1) = 1
    corr        t ≠ 0 ⇒ Σ_x χ(x) χ(x + t) = −1
  (χ(x)χ(x+t) = χ(x² + tx), discriminant t² ≠ 0, so QuadConic.sum_ne.)
  Lean 4 core only, no axioms.
-/
import lib.Circulant
import lib.QuadConic

namespace LibChiShift
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem chi_one (h10 : K.one ≠ K.zero) (h : Nat) : chi K h K.one = 1 := by
  unfold chi; rw [decide_eq_false h10, decide_eq_true (LibFinFourier.pw_one K h)]; rfl

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)
  (h : Nat) (hn : n + 1 = 2 * h)

include hK h10 hd hall hlen hfer hq hn in
/-- **t ≠ 0 ⇒ Σ_x χ(x)χ(x + t) = −1.** -/
theorem corr (u t : R) (hu : K.mul (K.add K.one K.one) u = K.one) (ht : t ≠ K.zero) :
    sum (toSemi LibInt.intR) (fun x => chi K h x * chi K h (K.add x t)) els = -1 := by
  have e : ∀ x, chi K h x * chi K h (K.add x t) = chi K h (LibQuadConic.qf K K.one t K.zero x) := by
    intro x
    rw [← chi_mul K hK h10 els hd hall n hlen hfer h hn]
    unfold LibQuadConic.qf
    rw [show K.mul x (K.add x t) = K.add (K.add (K.mul K.one (K.mul x x)) (K.mul t x)) K.zero by lib_ring]
  rw [sum_ext (toSemi LibInt.intR) _ _ e]
  have hD : LibQuadConic.disc K K.one t K.zero ≠ K.zero := by
    unfold LibQuadConic.disc
    rw [show K.add (K.mul t t) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) K.zero)) = K.mul t t by lib_ring]
    exact LibNoZD.mul_ne K hK ht ht
  rw [LibQuadConic.sum_ne K hK h10 els hd hall n hlen hfer hq h hn K.one t K.zero u hu hD, chi_one K h10 h]
  rfl

end LibChiShift

#print axioms LibChiShift.chi_one
#print axioms LibChiShift.corr
