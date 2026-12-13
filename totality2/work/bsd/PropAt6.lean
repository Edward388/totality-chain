/-
  bsd/PropAt6.lean — BSD goal T39F-E1c-4 (proportionality clause of MapsTo, one point at O): over K = Q[t]/(g) the
  second addition law L6 = bsd/LawTup6 at (O, P2) is −1 times P2 and at (P1, O) is P1 (P1, P2 affine, O = [0 : 1 : 0];
  bsd/LawAt6O, bsd/Law6AtO2), so valAt of L6 there is PropK-proportional to the sum P2 = O + P2, resp. P1 = P1 + O.
  With bsd/NzAt6 (L6 does not vanish there) this is the L6 part of MapsTo for these branches.
    x3_O_aff, y3_O_aff, z3_O_aff    the entries at (O, P2): P2 times −1
    x3_aff_O, y3_aff_O, z3_aff_O    the entries at (P1, O): P1 times 1
    prop_O_aff, prop_aff_O          the statements (bsd/PropScale.prop_scale_l, bsd/PtCases.prop_refl)
  Lean 4 core plus bsd/NzAt6, bsd/PtCases. Proofs by hand.
-/
import bsd.NzAt6
import bsd.PtCases

namespace PropAt6
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem x3_O_aff (E : WCurve) (x2 y2 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupX3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR] = CRing.mul KR x2 (CRing.neg KR (CRing.one KR)) := by
  rw [LawAt6O.X3_OP, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (-1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) x2 = CRing.mul KR x2 (CRing.neg KR (CRing.one KR))
  lib_ring

theorem y3_O_aff (E : WCurve) (x2 y2 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupY3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR] = CRing.mul KR y2 (CRing.neg KR (CRing.one KR)) := by
  rw [LawAt6O.Y3_OP, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (-1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) y2 = CRing.mul KR y2 (CRing.neg KR (CRing.one KR))
  lib_ring

theorem z3_O_aff (E : WCurve) (x2 y2 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupZ3 E)
      [CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR] = CRing.mul KR (CRing.one KR) (CRing.neg KR (CRing.one KR)) := by
  rw [LawAt6O.Z3_OP, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (-1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) (CRing.one KR) = CRing.mul KR (CRing.one KR) (CRing.neg KR (CRing.one KR))
  lib_ring

theorem x3_aff_O (E : WCurve) (x1 y1 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupX3 E)
      [x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR x1 (CRing.one KR) := by
  rw [Law6AtO2.X3_PO, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) x1 = CRing.mul KR x1 (CRing.one KR)
  lib_ring

theorem y3_aff_O (E : WCurve) (x1 y1 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupY3 E)
      [x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR y1 (CRing.one KR) := by
  rw [Law6AtO2.Y3_PO, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) y1 = CRing.mul KR y1 (CRing.one KR)
  lib_ring

theorem z3_aff_O (E : WCurve) (x1 y1 : Kt g) :
    evalG (CRing.add KR) (CRing.mul KR) (CRing.zero KR) (CRing.one KR) (kofIntK g n hg hg1) (LawTup6.tupZ3 E)
      [x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR] = CRing.mul KR (CRing.one KR) (CRing.one KR) := by
  rw [Law6AtO2.Z3_PO, ev_hom]
  show CRing.mul KR (CRing.mul KR (CRing.mul KR (castZ KR (1)) (CRing.mul KR (CRing.one KR) (CRing.one KR)))
      (CRing.one KR)) (CRing.one KR) = CRing.mul KR (CRing.one KR) (CRing.one KR)
  lib_ring

/-- **L6 at (O, P2) is proportional to P2 (P2 affine).** -/
theorem prop_O_aff (E : WCurve) (x2 y2 : Kt g) :
    PropK g (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)) [x2.1, y2.1, (CRing.one KR).1] := by
  have h := PropScale.prop_scale_l g n hg hg1 (CRing.neg KR (CRing.one KR)).1 [x2.1, y2.1, (CRing.one KR).1] [x2.1, y2.1, (CRing.one KR).1] (PtCases.prop_refl g n hg hg1 [x2.1, y2.1, (CRing.one KR).1])
  have e : valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)
      = [x2.1, y2.1, (CRing.one KR).1].map (fun a => kmul g a (CRing.neg KR (CRing.one KR)).1) := by
    show [evalK g (LawTup6.tupX3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val), evalK g (LawTup6.tupY3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val), evalK g (LawTup6.tupZ3 E) ([CRing.zero KR, CRing.one KR, CRing.zero KR, x2, y2, CRing.one KR].map Subtype.val)]
      = [kmul g x2.1 (CRing.neg KR (CRing.one KR)).1, kmul g y2.1 (CRing.neg KR (CRing.one KR)).1, kmul g (CRing.one KR).1 (CRing.neg KR (CRing.one KR)).1]
    rw [← eval_val g n hg hg1 (LawTup6.tupX3 E), ← eval_val g n hg hg1 (LawTup6.tupY3 E),
      ← eval_val g n hg hg1 (LawTup6.tupZ3 E), x3_O_aff g n hg hg1 E x2 y2, y3_O_aff g n hg hg1 E x2 y2,
      z3_O_aff g n hg hg1 E x2 y2]
    all_goals rfl
  rw [e]
  exact h

/-- **L6 at (P1, O) is proportional to P1 (P1 affine).** -/
theorem prop_aff_O (E : WCurve) (x1 y1 : Kt g) :
    PropK g (valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)) [x1.1, y1.1, (CRing.one KR).1] := by
  have h := PropScale.prop_scale_l g n hg hg1 (CRing.one KR).1 [x1.1, y1.1, (CRing.one KR).1] [x1.1, y1.1, (CRing.one KR).1] (PtCases.prop_refl g n hg hg1 [x1.1, y1.1, (CRing.one KR).1])
  have e : valAt g [LawTup6.tupX3 E, LawTup6.tupY3 E, LawTup6.tupZ3 E] ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)
      = [x1.1, y1.1, (CRing.one KR).1].map (fun a => kmul g a (CRing.one KR).1) := by
    show [evalK g (LawTup6.tupX3 E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup6.tupY3 E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val), evalK g (LawTup6.tupZ3 E) ([x1, y1, CRing.one KR, CRing.zero KR, CRing.one KR, CRing.zero KR].map Subtype.val)]
      = [kmul g x1.1 (CRing.one KR).1, kmul g y1.1 (CRing.one KR).1, kmul g (CRing.one KR).1 (CRing.one KR).1]
    rw [← eval_val g n hg hg1 (LawTup6.tupX3 E), ← eval_val g n hg hg1 (LawTup6.tupY3 E),
      ← eval_val g n hg hg1 (LawTup6.tupZ3 E), x3_aff_O g n hg hg1 E x1 y1, y3_aff_O g n hg hg1 E x1 y1,
      z3_aff_O g n hg hg1 E x1 y1]
    all_goals rfl
  rw [e]
  exact h

end

end PropAt6

#print axioms PropAt6.x3_O_aff
#print axioms PropAt6.y3_O_aff
#print axioms PropAt6.z3_O_aff
#print axioms PropAt6.x3_aff_O
#print axioms PropAt6.y3_aff_O
#print axioms PropAt6.z3_aff_O
#print axioms PropAt6.prop_O_aff
#print axioms PropAt6.prop_aff_O
