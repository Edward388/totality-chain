/-
  bsd/PropAt9.lean — BSD goal T39F-E1c-4 (proportionality clause of MapsTo for the first law L9 = bsd/LawTup9 when
  the first point is O): over K = Q[t]/(g), L9(O, P2) = s · P2 with s = 3 y2 + (a1 a2 + 3 a3) (P2 = [x2 : y2 : 1],
  bsd/LawAtOP), and L9(O, O) = 3 · O (bsd/LawAtO), so valAt of L9 there is PropK-proportional to the sum P2 = O + P2,
  resp. O = O + O, whether or not s vanishes (PropK needs no nonvanishing).
    x3_O_aff, y3_O_aff, z3_O_aff    the entries at (O, P2): P2 times s
    x3_O_O, y3_O_O, z3_O_O          the entries at (O, O): O times 3
    prop_O_aff, prop_O_O            the statements (bsd/PropScale.prop_scale_l, bsd/PtCases.prop_refl)
  Lean 4 core plus bsd/LawAtOP, bsd/KEval, bsd/PtCases. Proofs by hand.
-/
import bsd.LawAtOP
import bsd.ThreeNz
import bsd.PtCases

namespace PropAt9
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem x3_O_aff (E : WCurve) (x2 y2 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupX3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR] = CRing.mul KR x2 (CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR)))) := by
  rw [LawAtOP.X3_OP]
  lib_ring

theorem y3_O_aff (E : WCurve) (x2 y2 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupY3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR] = CRing.mul KR y2 (CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR)))) := by
  rw [LawAtOP.Y3_OP]
  lib_ring

theorem z3_O_aff (E : WCurve) (x2 y2 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupZ3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR] = CRing.mul KR (CRing.one KR) (CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR)))) := by
  rw [LawAtOP.Z3_OP]
  lib_ring

theorem x3_O_O (E : WCurve) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupX3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.zero KR) (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) := by
  rw [LawAtO.X3_OO]
  lib_ring

theorem y3_O_O (E : WCurve) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupY3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.one KR) (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) := by
  rw [LawAtO.Y3_OO]
  lib_ring

theorem z3_O_O (E : WCurve) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup9.tupZ3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.zero KR) (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) := by
  rw [LawAtO.Z3_OO]
  lib_ring

/-- **L9 at (O, P2) is proportional to P2 (P2 affine).** -/
theorem prop_O_aff (E : WCurve) (x2 y2 : Kt g) :
    PropK g (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)) [x2.1, y2.1, (CRing.one KR).1] := by
  have h := PropScale.prop_scale_l g n hg hg1 ((CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR))))).1 [x2.1, y2.1, (CRing.one KR).1] [x2.1, y2.1, (CRing.one KR).1] (PtCases.prop_refl g n hg hg1 [x2.1, y2.1, (CRing.one KR).1])
  have e : valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)
      = [x2.1, y2.1, (CRing.one KR).1].map (fun a => kmul g a ((CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR))))).1) := by
    show [evalK g (LawTup9.tupX3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val), evalK g (LawTup9.tupY3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val), evalK g (LawTup9.tupZ3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)]
      = [kmul g x2.1 ((CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR))))).1, kmul g y2.1 ((CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR))))).1, kmul g (CRing.one KR).1 ((CRing.mul KR (CRing.mul KR (CRing.one KR) (CRing.one KR)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3)))) y2) (CRing.mul KR (kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (CRing.one KR))))).1]
    rw [← eval_val g n hg hg1 (LawTup9.tupX3 E), ← eval_val g n hg hg1 (LawTup9.tupY3 E),
      ← eval_val g n hg hg1 (LawTup9.tupZ3 E), x3_O_aff g n hg hg1 E x2  y2, y3_O_aff g n hg hg1 E x2  y2,
      z3_O_aff g n hg hg1 E x2  y2]
    all_goals rfl
  rw [e]
  exact h

/-- **L9 at (O, O) is proportional to O.** -/
theorem prop_O_O (E : WCurve) :
    PropK g (valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1] := by
  have h := PropScale.prop_scale_l g n hg hg1 ((kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3))))).1 [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1] [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1] (PtCases.prop_refl g n hg hg1 [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1])
  have e : valAt g [LawTup9.tupX3 E, LawTup9.tupY3 E, LawTup9.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)
      = [(CRing.zero KR).1, (CRing.one KR).1, (CRing.zero KR).1].map (fun a => kmul g a ((kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3))))).1) := by
    show [evalK g (LawTup9.tupX3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup9.tupY3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup9.tupZ3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)]
      = [kmul g (CRing.zero KR).1 ((kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3))))).1, kmul g (CRing.one KR).1 ((kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3))))).1, kmul g (CRing.zero KR).1 ((kofIntK g n hg hg1 (evI (LawTup9.aρ E) (.c (3))))).1]
    rw [← eval_val g n hg hg1 (LawTup9.tupX3 E), ← eval_val g n hg hg1 (LawTup9.tupY3 E),
      ← eval_val g n hg hg1 (LawTup9.tupZ3 E), x3_O_O g n hg hg1 E, y3_O_O g n hg hg1 E,
      z3_O_O g n hg hg1 E]
    all_goals rfl
  rw [e]
  exact h

end

end PropAt9

#print axioms PropAt9.x3_O_aff
#print axioms PropAt9.y3_O_aff
#print axioms PropAt9.z3_O_aff
#print axioms PropAt9.x3_O_O
#print axioms PropAt9.y3_O_O
#print axioms PropAt9.z3_O_O
#print axioms PropAt9.prop_O_aff
#print axioms PropAt9.prop_O_O
