/-
  bsd/MapsAtO2.lean — BSD goal T39F-E1c-4 (the addition map at a point O, the second point): the cover
  bsd/MapsAtO.cov = [L9, L6] sends (P1, O) to P1 for affine P1 = [x1 : y1 : 1] over K = Q[t]/(g) with 1 ≠ 0:
  L6 does not vanish there (bsd/NzAt6.nz_aff_O) and both laws are proportional to P1 (bsd/PropAt6.prop_aff_O,
  bsd/PropAt9b.prop_aff_O).
    maps_aff_O    the statement
  Lean 4 core plus bsd/MapsAtO, bsd/PropAt9b. Proofs by hand.
-/
import bsd.MapsAtO
import bsd.PropAt9b

namespace MapsAtO2
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr MapsAtO

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The cover sends (P1, O) to P1 for affine P1.** -/
theorem maps_aff_O (hone : kone g ≠ []) (E : WCurve) (x1 y1 : Kt g) : MapsTo g (cov E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val) [x1.1, y1.1, (CRing.one KR).1] := by
  refine ⟨⟨(CRing.one KR).1, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), hone⟩,
    ⟨_, List.Mem.tail _ (List.Mem.head _), NzAt6.nz_aff_O g n hg hg1 hone E x1 y1⟩, ?_⟩
  intro tup htup _
  exact mem2 (fun tup => PropK g (valAt g tup ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) [x1.1, y1.1, (CRing.one KR).1]) _ _
    (PropAt9b.prop_aff_O g n hg hg1 E x1 y1) (PropAt6.prop_aff_O g n hg hg1 E x1 y1) tup htup

end

end MapsAtO2

#print axioms MapsAtO2.maps_aff_O
