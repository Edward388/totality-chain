/-
  bsd/TanLam.lean — BSD goal T39F-E1c-4 -3 (the tangent branch of the second clause of stmt/bsdf/Sha.AffAddK):
  for affine points (x1, y1), (x2, y2) of E over K = Q[t]/(g) (g an NF) with x1 = x2 and
  s = y1 + y2 + a1 x2 + a3 nonzero, the second point is the first one (bsd/YCases.y_cases: the other root
  y2 = -y1 - a1 x1 - a3 would give s = 0) and the tangent slope exists: its denominator 2 y1 + a1 x1 + a3 equals s
  (bsd/LamEx.lam_tan).
    tan_lam   y2 = y1 and the slope lam of the tangent branch exists
  Lean 4 core plus bsd/YCases, bsd/LamEx. Proofs by hand.
-/
import bsd.YCases
import bsd.LamEx

namespace TanLam
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **The tangent branch: the two points agree and the tangent slope exists.** -/
theorem tan_lam (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hx : x1.1 = x2.1)
    (hs : ¬ kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3) = []) :
    y2 = y1 ∧ ∃ lam : QP, KElt g lam ∧
      kmul g lam (kadd g (kadd g (kmul g (kofInt g 2) y1.1) (kmul g (kofInt g E.a1) x1.1)) (kofInt g E.a3)) =
        kadd g (kadd g (kadd g (kmul g (kofInt g 3) (kmul g x1.1 x1.1))
          (kmul g (kofInt g (2 * E.a2)) x1.1)) (kofInt g E.a4)) (kneg g (kmul g (kofInt g E.a1) y1.1)) := by
  have ex : x2 = x1 := (Subtype.ext hx).symm
  rw [ex] at h2 hs
  cases YCases.y_cases g n hg hg1 hnf E x1 y1 y2 h1 h2 with
  | inl e =>
    rw [e] at hs
    have eD : CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 2) y1)
          (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1)) (kofIntK g n hg hg1 E.a3)
        = CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
          (kofIntK g n hg hg1 E.a3) := by
      rw [kofIntK_castZ g n hg hg1 2]
      lib_ring
    exact ⟨e, LamEx.lam_tan g n hg hg1 hnf E x1 y1 (fun hD => hs ((congrArg Subtype.val eD).symm.trans hD))⟩
  | inr e =>
    refine (hs ?_).elim
    have hz : CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
        (kofIntK g n hg hg1 E.a3) = CRing.zero KR := by
      rw [e]
      lib_ring
    exact congrArg Subtype.val hz

end

end TanLam

#print axioms TanLam.tan_lam
