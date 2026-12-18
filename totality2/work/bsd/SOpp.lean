/-
  bsd/SOpp.lean — BSD goal T39F-E1c-4 -3 (the first clause of AffAddK): when x1 = x2 and
  s = y1 + y2 + a1 x2 + a3 = 0 (the condition of stmt/bsdf/Sha.AffAddK, on canonical representatives), the
  second point is the opposite point y2 = -y1 - a1 x1 - a3, so the six-term tuple bsd/LawTup6 takes the value
  [0 : s'^3 : 0], proportional to O (bsd/Opp6.prop_opp).
    s_opp      y2 = -y1 - a1 x1 - a3
    aff_O      PropK (valAt L6 [x1, y1, 1, x2, y2, 1]) O
  Lean 4 core plus bsd/Opp6. Proofs by hand.
-/
import bsd.Opp6

namespace SOpp
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **x1 = x2 and s = 0 give the opposite point.** -/
theorem s_opp (E : WCurve) (x1 y1 x2 y2 : Kt g) (hx : x1.1 = x2.1)
    (hs : kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3) = []) :
    y2 = CRing.add KR (CRing.add KR (CRing.neg KR y1)
      (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))) (CRing.neg KR (kofIntK g n hg hg1 E.a3)) := by
  have ex : x2 = x1 := (Subtype.ext hx).symm
  subst ex
  have hz : CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2))
      (kofIntK g n hg hg1 E.a3) = CRing.zero KR := Subtype.ext hs
  calc y2 = CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR y1 y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2))
      (kofIntK g n hg hg1 E.a3)) (CRing.add KR (CRing.add KR (CRing.neg KR y1)
        (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))) := by
        lib_ring
    _ = CRing.add KR (CRing.zero KR) (CRing.add KR (CRing.add KR (CRing.neg KR y1)
        (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))) := by
        rw [hz]
    _ = _ := by lib_ring

/-- **The first clause: the six-term tuple is proportional to O.** -/
theorem aff_O (E : WCurve) (x1 y1 x2 y2 : Kt g) (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = [])
    (hx : x1.1 = x2.1)
    (hs : kadd g (kadd g (kadd g y1.1 y2.1) (kmul g (kofInt g E.a1) x2.1)) (kofInt g E.a3) = []) :
    PropK g (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E]
      ([x1, y1, CRing.one KR, x2, y2, CRing.one KR].map Subtype.val)) (OK g) := by
  have ey := s_opp g n hg hg1 E x1 y1 x2 y2 hx hs
  have ex : x2 = x1 := (Subtype.ext hx).symm
  subst ex
  subst ey
  exact Opp6.prop_opp g n hg hg1 E x2 y1 h1

end

end SOpp

#print axioms SOpp.s_opp
#print axioms SOpp.aff_O
