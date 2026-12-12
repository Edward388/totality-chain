/-
  bsd/TorsionTwo.lean — T39 (goal G289g): E_42486(ℚ) has no point of order 4.
  If 2P = T for a point T of E[2], then T has the class of a double, (1, 1) (bsd/PtCls2.cls_add with β ⊕ β = 0),
  while the three points of E[2] have the nonzero classes of Rank3Final.cls_torP; the class of an abscissa is unique
  (bsd/PtCls.same_x).  So 2P ∈ E[2] forces 2P = O, i.e. the 2-power torsion of E(ℚ) is E[2].
    no_four_torsion    add P P = torP s t  ⇒  s = false ∧ t = false
  Lean 4 core plus bsd/Rank3Final.
-/
import bsd.Rank3Final

namespace TorsionTwo
open DetChain LibRing LibRat QModel QCls B5S TransStep TransStep2 StepFull PtAdd QDec DblCls PtCls PtCls2 Rank3Final

/-- **No rational point of order 4.** -/
theorem no_four_torsion (P : Pt) (o : OnPt P) (s t : Bool) (h : add P P = torP s t) : s = false ∧ t = false := by
  obtain ⟨β, β', c, _⟩ := cls_exists P o
  have cR := cls_add P P β β' β β' o o c c
  rw [xor_self, xor_self, h] at cR
  have cT := cls_torP s t
  cases s with
  | false =>
    cases t with
    | false => exact ⟨rfl, rfl⟩
    | true => exact Bool.noConfusion (congrArg B5.a (same_x nQ _ _ _ _ cR cT).1)
  | true =>
    cases t with
    | false => exact Bool.noConfusion (congrArg B5.s (same_x zeroQ _ _ _ _ cR cT).1)
    | true => exact Bool.noConfusion (congrArg B5.s (same_x (negQ nQ) _ _ _ _ cR cT).1)

end TorsionTwo

#print axioms TorsionTwo.no_four_torsion
