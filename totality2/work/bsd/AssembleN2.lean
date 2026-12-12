/-
  bsd/AssembleN2.lean — T39 (goal G289f-4h-6, tool): bsd/AssembleN.img_of_clear when the translation points clear a
  class only to a first coordinate in a set of representatives (curves whose image V does not project onto all first
  coordinates): the final hypothesis excludes every class reached by the clearing, whatever its first coordinate
  (first coordinate 1 by FinObs.fin_gen, the others by FinObs1/OddObsG).
    img_of_clear2
  Lean 4 core plus bsd/AssembleN.
-/
import bsd.AssembleN

namespace AssembleN2
open DetChain LibRing LibRat QModel QCls B5S SqUniqueL SqClassL QModelN TransStepL StepN PtAdd PtAddN DblClsN
  PtClsN Rank3FinalN AssembleN

/-- **The Selmer bound from a partial clearing certificate.** -/
theorem img_of_clear2 (n : Q) (ps : List Nat) (D : TorData n ps) (H : Hyp n ps D) (inV : CL → CL → Bool)
    (vtor : ∀ s t : Bool, inV (tcA ps D s t) (tcB ps D s t) = true)
    (hex : ∀ x y : Q, OnEn n x y → NDn n x → ∃ β β' : CL, WF ps β ∧ WF ps β' ∧ HCc n ps x β β')
    (comb : CL → List TP) (hok : ∀ β : CL, ∀ t, t ∈ comb β → TPok n ps inV t)
    (hfin2 : ∀ β β' : CL, WF ps β → WF ps β' → ∀ x y : Q,
      St n ps inV x y (applyL (comb β) β β').1 (applyL (comb β) β β').2 → False) :
    ∀ x y : Q, OnEn n x y → NDn n x → ∃ β β' : CL, WF ps β ∧ WF ps β' ∧ HCc n ps x β β' ∧ inV β β' = true := by
  intro x y o nd
  obtain ⟨β, β', w, w', hc⟩ := hex x y o nd
  cases hv : inV β β' with
  | true => exact ⟨β, β', w, w', hc, hv⟩
  | false =>
    have hs : St n ps inV x y β β' := ⟨o, nd, hc, w, w', hv⟩
    obtain ⟨x1, y1, h1⟩ := trans_list n ps D H inV vtor (comb β) (hok β) x y β β' hs
    exact (hfin2 β β' w w' x1 y1 h1).elim

end AssembleN2

#print axioms AssembleN2.img_of_clear2
