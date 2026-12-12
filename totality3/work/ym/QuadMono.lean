/-
  ym/QuadMono — T45, G56e-4b5 [T1] route (P): a quadratic a − 2bz + cz² (c ≥ 0) is nonincreasing on [0, b/c]:
      quad_mono   0 ≤ c, 0 ≤ z ≤ ζ, cζ ≤ b, 0 ≤ a − 2bζ + cζ²  ⇒  0 ≤ a − 2bz + cz²
  (Q(z) − Q(ζ) = (ζ − z)(2b − c(z + ζ)) ≥ 0.) Used for the convexity G_e − 2G_{e+1} + G_{e+2} ≥ 0 at all e ≥ m.
  Lean 4 core only, no axioms.
-/
import ym.BDom
import ym.DiagCIg

namespace QuadMono

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem quad_mono (a b c z ζ : R) (hc : O.le K.zero c) (hz0 : O.le K.zero z) (hzζ : O.le z ζ)
    (hcb : O.le (K.mul c ζ) b) (hQ : O.le K.zero (K.add (K.add a (K.neg (K.mul (K.add b b) ζ))) (K.mul c (K.mul ζ ζ)))) :
    O.le K.zero (K.add (K.add a (K.neg (K.mul (K.add b b) z))) (K.mul c (K.mul z z))) := by
  -- 2b − c(z+ζ) = (b − cζ) + (b − cz) ≥ 0, since cz ≤ cζ ≤ b
  have h1 := BDom.subNN K O _ _ hcb
  have hcz : O.le (K.mul c z) (K.mul c ζ) := by
    have t := O.mul_le_mul_right _ _ c hzζ hc
    rw [K.mul_comm z c, K.mul_comm ζ c] at t
    exact t
  have h2 := BDom.subNN K O _ _ (O.le_trans _ _ _ hcz hcb)
  have hd := BDom.subNN K O _ _ hzζ
  have hprod := O.mul_nonneg _ _ hd (HeatGoodL.add_nn K O _ _ h1 h2)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ hQ hprod) (N0Close.le_eq K O _ _ ?_)
  lib_ring

end QuadMono

#print axioms QuadMono.quad_mono
