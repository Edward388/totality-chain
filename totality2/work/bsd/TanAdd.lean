/-
  bsd/TanAdd.lean — BSD goal T39F-E1c-4 -5 (the tangent branch of stmt/bsdf/Sha.AffAddK): for affine points
  P1 = (x1, y1), P2 = (x2, y2) of E over K = Q[t]/(g) (g an NF) with x1 = x2, the value of the nine-term tuple
  bsd/LawTup9 at (P1, P2) satisfies the second clause of AffAddK: with s = y1 + y2 + a1 x2 + a3 not zero,
  y2 = y1 (bsd/TanLam.tan_lam), the slope exists with the tangent equation (bsd/PropK9T.tan_prop,
  bsd/TanBridge.tan_aff) and the value is proportional to the tangent sum [x3 : y3 : 1]. The first clause
  (x1 = x2 and s = 0) does not apply since s is not zero; that case uses the six-term law (bsd/SOpp.aff_O).
    aff_tan     the statement
  Lean 4 core plus bsd/PropK9T, bsd/TanBridge, bsd/TanLam. Proofs by hand.
-/
import bsd.PropK9T
import bsd.TanBridge
import bsd.TanLam

namespace TanAdd
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The tangent branch of the affine addition relation** (s not zero). -/
theorem aff_tan (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hx : x1.1 = x2.1)
    (hsn : ¬ kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3) = []) :
    AffAddK g E x1.1 y1.1 x2.1 y2.1 (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E]
      ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) := by
  unfold AffAddK
  intro c s
  refine ⟨fun h => absurd h.2 hsn, fun _ => ?_⟩
  have hs' := hsn
  obtain ⟨ey, -⟩ := TanLam.tan_lam g n hg hg1 hnf E x1 y1 x2 y2 h1 h2 hx hs'
  have ex : x2 = x1 := (Subtype.ext hx).symm
  subst y2
  subst x2
  have eD : CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
        (kofIntK g n hg hg1 E.a3)
      = CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
        (kofIntK g n hg hg1 E.a3) := by lib_ring
  have hsK : CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
      (kofIntK g n hg hg1 E.a3) ≠ CRing.zero KR := fun hz => hs' (congrArg Subtype.val (eD.trans hz))
  obtain ⟨L, hL, hP⟩ := PropK9T.tan_prop g n hg hg1 hnf E x1 y1 (Z3Aff6.on_curve g n hg hg1 E x1 y1 h1) hsK
  exact ⟨L.1, L.2, Or.inr ⟨rfl, TanBridge.tan_aff g n hg hg1 E x1 y1 L hL⟩, hP⟩

end

end TanAdd

#print axioms TanAdd.aff_tan
