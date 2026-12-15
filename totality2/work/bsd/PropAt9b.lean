/-
  bsd/PropAt9b.lean — BSD goal T39F-E1c-4 (proportionality clause of MapsTo for L9 = bsd/LawTup9 when the second
  point is O): over K = Q[t]/(g), L9(P1, O) = s · P1 with s = c1 + 3 y1 + c3 x1 (c1, c3 integer polynomials in the
  coefficients of E; bsd/LawAtPO9 with z1 = y = 1), so valAt of L9 there is PropK-proportional to P1 = P1 + O.
    x3_aff_O, y3_aff_O, z3_aff_O    the entries: P1 times s
    prop_aff_O                      the statement
  Lean 4 core plus bsd/LawAtPO9, bsd/PropAt9. Proofs by hand.
-/
import bsd.LawAtPO9
import bsd.PropAt9

namespace PropAt9b
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem x3_aff_O (E : WCurve) (x1 y1 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupX3 E)
      [x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR x1 (CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1)) := by
  rw [LawAtPO9.X3_PO]
  lib_ring

theorem y3_aff_O (E : WCurve) (x1 y1 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupY3 E)
      [x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR y1 (CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1)) := by
  rw [LawAtPO9.Y3_PO]
  lib_ring

theorem z3_aff_O (E : WCurve) (x1 y1 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupZ3 E)
      [x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.one KR) (CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1)) := by
  rw [LawAtPO9.Z3_PO]
  lib_ring

/-- **L9 at (P1, O) is proportional to P1 (P1 affine).** -/
theorem prop_aff_O (E : WCurve) (x1 y1 : Kt g) :
    PropK g (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) [x1.1, y1.1, (CRing.one KR).1] := by
  have h := PropScale.prop_scale_l g n hg hg1 ((CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1))).1 [x1.1, y1.1, (CRing.one KR).1] [x1.1, y1.1, (CRing.one KR).1] (PtCases.prop_refl g n hg hg1 [x1.1, y1.1, (CRing.one KR).1])
  have e : valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)
      = [x1.1, y1.1, (CRing.one KR).1].map (fun a => kmul g a ((CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1))).1) := by
    show [evalK g (LawTup9.tupX3 E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup9.tupY3 E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup9.tupZ3 E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)]
      = [kmul g x1.1 ((CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1))).1, kmul g y1.1 ((CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1))).1, kmul g (CRing.one KR).1 ((CRing.add KR (CRing.add KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.mul (.c (-1)) (.v 0)) (.v 1)))) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y1)) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.mul (.c (3)) (.v 0)))) x1))).1]
    rw [← eval_val g n hg hg1 (LawTup9.tupX3 E), ← eval_val g n hg hg1 (LawTup9.tupY3 E),
      ← eval_val g n hg hg1 (LawTup9.tupZ3 E), x3_aff_O g n hg hg1 E x1 y1, y3_aff_O g n hg hg1 E x1 y1,
      z3_aff_O g n hg hg1 E x1 y1]
    all_goals rfl
  rw [e]
  exact h

end

end PropAt9b

#print axioms PropAt9b.x3_aff_O
#print axioms PropAt9b.y3_aff_O
#print axioms PropAt9b.z3_aff_O
#print axioms PropAt9b.prop_aff_O
