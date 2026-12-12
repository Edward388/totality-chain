/-
  bsd/CubeZero.lean — BSD goal T39F-E1c-4 (the case Z = 0): in K = ℚ[t]/(g) (NF g) a square or a cube that is zero
  forces the element to be zero. On Y²Z = X³ + aXZ² + bZ³ the case Z = 0 gives X³ = 0, so X = 0 and the
  representative is [0 : Y : 0].
    sq_zero, cube_zero
  Lean 4 core plus bsd/KDom. Proofs by hand.
-/
import bsd.KDom

namespace CubeZero
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing KDom

/-- **A zero square comes from zero.** -/
theorem sq_zero (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (a : Kt g)
    (h : (kRing g n hg hg1).mul a a = (kRing g n hg hg1).zero) : a.1 = [] := by
  cases dom g n hg hg1 hnf a a h with
  | inl e => exact e
  | inr e => exact e

/-- **A zero cube comes from zero.** -/
theorem cube_zero (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (hnf : NF g) (a : Kt g)
    (h : (kRing g n hg hg1).mul a ((kRing g n hg hg1).mul a a) = (kRing g n hg hg1).zero) : a.1 = [] := by
  cases dom g n hg hg1 hnf a ((kRing g n hg hg1).mul a a) h with
  | inl e => exact e
  | inr e =>
    have e2 : (kRing g n hg hg1).mul a a = (kRing g n hg hg1).zero := Subtype.ext e
    exact sq_zero g n hg hg1 hnf a e2

end CubeZero

#print axioms CubeZero.sq_zero
#print axioms CubeZero.cube_zero
