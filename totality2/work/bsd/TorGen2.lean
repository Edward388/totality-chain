/-
  bsd/TorGen2.lean — T39 (goal G289f-4f, instance): the relations PtClsN2.TorRel for the torsion data of E_42486
  (by rfl), and the general additivity PtClsN2.cls_addN specialised to n = 42486, ps = [2, 3, 73, 97].
    tr42486          δ(Tᵢ) ⊕ δ(Tⱼ) = δ(Tₖ) for E_42486
    cls_add_42486    the 2-descent class is additive on E_42486(ℚ) (general machinery at n = 42486)
  Lean 4 core plus bsd/PtClsN2, bsd/TorGen.
-/
import bsd.PtClsN2
import bsd.TorGen

namespace TorGen2
open DetChain LibRing LibRat QModel QModelN PtAdd PtAddN PtClsN PtClsN2 TorGen

theorem tr42486 : TorRel nQ P4 td42486 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

/-- **Additivity of the class on E_42486, from the general-n theorem.** -/
theorem cls_add_42486 : ∀ (P1 P2 : Pt) (β1 β2 γ1 γ2 : CL), OnPtN nQ P1 → OnPtN nQ P2 →
    ClsPtN nQ P4 td42486 P1 β1 β2 → ClsPtN nQ P4 td42486 P2 γ1 γ2 →
    ClsPtN nQ P4 td42486 (addN nQ P1 P2) (cxor β1 γ1) (cxor β2 γ2) :=
  cls_addN nQ P4 chk_P4 pos_P4 td42486 tr42486 PtCls.n_ne h0n_42486 hn0_42486 hm0_42486

end TorGen2

#print axioms TorGen2.tr42486
#print axioms TorGen2.cls_add_42486
