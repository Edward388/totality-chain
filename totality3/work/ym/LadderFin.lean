/-
  ym/LadderFin — T45, G78g route (B): the ladder with finitely many rungs. RungB.ladder_B / ladder_end ask for the
  rung step at every k; a certified ladder has rungs only for k < Kend. Here the rung hypothesis is required for
  k < Kend only, which is all that the induction up to Kend uses. Lean 4 core only, no axioms.
-/
import ym.LadderEnd

namespace LadderFin

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **finitely many rungs carry the comparison up to the last reference** -/
theorem ladder_fin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X) (hX : X.length = M + 2) (Ref : Nat → List R) (Kend : Nat)
    (hrung : ∀ k, k < Kend → ∀ (Y : List R), L1Full.Good K O Y → Y.length = FlowIter.itM M k + 2 →
      FlowCmp.Below K O Y (Ref k) → FlowCmp.Below K O (FlowStep.mk K O F Y (FlowIter.itM M k)) (Ref (k + 1)))
    (hb0 : FlowCmp.Below K O X (Ref 0)) :
    ∀ k, k ≤ Kend → FlowCmp.Below K O (FlowIter.itX K O F X M k) (Ref k) ∧ L1Full.Good K O (FlowIter.itX K O F X M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F X M k) ∧ (FlowIter.itX K O F X M k).length = FlowIter.itM M k + 2
  | 0, _ => ⟨hb0, hXg, hXa, hX⟩
  | k + 1, hk => by
    have ⟨hb, hg, ha, hl⟩ := ladder_fin h1 h10 X M hXg hXa hX Ref Kend hrung hb0 k (Nat.le_trans (Nat.le_succ k) hk)
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    exact ⟨hrung k hk _ hg hl hb, fs.1, fs.2, FlowStep.len_mk K O F _ _⟩

/-- **the end of a finite ladder**: the last reference in RC(σ₀) keeps the flow in the ratio class -/
theorem ladder_end_fin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X) (hX : X.length = M + 2) (Ref : Nat → List R) (Kend : Nat)
    (hrung : ∀ k, k < Kend → ∀ (Y : List R), L1Full.Good K O Y → Y.length = FlowIter.itM M k + 2 →
      FlowCmp.Below K O Y (Ref k) → FlowCmp.Below K O (FlowStep.mk K O F Y (FlowIter.itM M k)) (Ref (k + 1)))
    (hb0 : FlowCmp.Below K O X (Ref 0)) (σ : Nat → R) (hσ : ∀ i, O.le K.zero (σ i))
    (hstep : ∀ i, O.le (pwR K (K.add (K.add (σ i) (σ i)) (K.add (σ i) (σ i))) 4) (σ (i + 1)))
    (hR : RatioStep.RC K O (σ 0) (Ref Kend)) :
    ∀ j, RatioStep.RC K O (σ j) (FlowIter.itX K O F (FlowIter.itX K O F X M Kend) (FlowIter.itM M Kend) j) := by
  have L := ladder_fin K O F h1 h10 X M hXg hXa hX Ref Kend hrung hb0 Kend (Nat.le_refl _)
  have r0 := FlowRC.below_RC K O (σ 0) (hσ 0) _ _ L.1 hR
  intro j
  exact (FlowRatio.flow_ratio K O F h1 h10 _ _ L.2.1 L.2.2.1 L.2.2.2 σ hσ hstep r0 j).2.2.2

/-- **the Wilson ladder with finitely many rungs** (β = 2t ≤ 8) -/
theorem wilson_ladder_fin (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht4 : O.le t (cN K 4)) (htne : t ≠ K.zero) (M : Nat) (hM : 63 ≤ M) (Ref : Nat → List R) (Kend : Nat)
    (hrung : ∀ k, k < Kend → ∀ (Y : List R), L1Full.Good K O Y → Y.length = FlowIter.itM M k + 2 →
      FlowCmp.Below K O Y (Ref k) → FlowCmp.Below K O (FlowStep.mk K O F Y (FlowIter.itM M k)) (Ref (k + 1)))
    (hb0 : FlowCmp.Below K O (WilsonCone.wl K O F t 28 (M + 2)) (Ref 0)) (σ : Nat → R)
    (hσ : ∀ i, O.le K.zero (σ i))
    (hstep : ∀ i, O.le (pwR K (K.add (K.add (σ i) (σ i)) (K.add (σ i) (σ i))) 4) (σ (i + 1)))
    (hR : RatioStep.RC K O (σ 0) (Ref Kend)) :
    ∀ j, RatioStep.RC K O (σ j)
      (FlowIter.itX K O F (FlowIter.itX K O F (WilsonCone.wl K O F t 28 (M + 2)) M Kend) (FlowIter.itM M Kend) j) := by
  have w0 := WilsonFlowBig.wilson_flow8 K O F h1 h10 t ht0 ht4 htne M hM 0
  exact ladder_end_fin K O F h1 h10 _ M w0.1 w0.2.1 w0.2.2 Ref Kend hrung hb0 σ hσ hstep hR

end LadderFin

#print axioms LadderFin.ladder_fin
#print axioms LadderFin.ladder_end_fin
#print axioms LadderFin.wilson_ladder_fin
