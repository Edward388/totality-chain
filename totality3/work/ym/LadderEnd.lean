/-
  ym/LadderEnd — T45, G78g route (B): the whole ladder for the Wilson start. For β = 2t ≤ 8 (t ≤ 4) the truncated
  Wilson weight (truncation 29, length M + 2 ≥ 65) is v-good with nonincreasing a (WilsonFlowBig.wilson_flow8); if it
  lies below the first reference and every rung carries "below Ref k" to "below Ref (k+1)", then after the last rung
  Kend the MK flow stays in the ratio class RC(σ_j) for every later step (RungB.ladder_end). Lean 4 core only, no axioms.
-/
import ym.RungB
import ym.WilsonFlowBig

namespace LadderEnd

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the Wilson ladder**: Wilson start (β ≤ 8) below Ref 0, all rungs, and the end reference in RC(σ₀) with
  (4σ_j)⁴ ≤ σ_{j+1} give the flow in the ratio class after Kend steps -/
theorem wilson_ladder (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht4 : O.le t (cN K 4)) (htne : t ≠ K.zero) (M : Nat) (hM : 63 ≤ M) (Ref : Nat → List R)
    (hrung : ∀ k (Y : List R), L1Full.Good K O Y → Y.length = FlowIter.itM M k + 2 → FlowCmp.Below K O Y (Ref k) →
      FlowCmp.Below K O (FlowStep.mk K O F Y (FlowIter.itM M k)) (Ref (k + 1)))
    (hb0 : FlowCmp.Below K O (WilsonCone.wl K O F t 28 (M + 2)) (Ref 0)) (Kend : Nat) (σ : Nat → R)
    (hσ : ∀ i, O.le K.zero (σ i))
    (hstep : ∀ i, O.le (pwR K (K.add (K.add (σ i) (σ i)) (K.add (σ i) (σ i))) 4) (σ (i + 1)))
    (hR : RatioStep.RC K O (σ 0) (Ref Kend)) :
    ∀ j, RatioStep.RC K O (σ j)
      (FlowIter.itX K O F (FlowIter.itX K O F (WilsonCone.wl K O F t 28 (M + 2)) M Kend) (FlowIter.itM M Kend) j) := by
  have w0 := WilsonFlowBig.wilson_flow8 K O F h1 h10 t ht0 ht4 htne M hM 0
  exact RungB.ladder_end K O F h1 h10 _ M w0.1 w0.2.1 w0.2.2 Ref hrung hb0 Kend σ hσ hstep hR

end LadderEnd

#print axioms LadderEnd.wilson_ladder
