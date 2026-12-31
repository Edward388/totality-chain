/-
  lib/RegionBox.lean — T46 shared library (G1946): positivity on a box intersected with a semialgebraic region
  {g_j ≥ 0}: P ≡ R + Σ σ_j·g_j (identity checked by identG), R ≥ 0 and every multiplier σ_j ≥ 0 on [0, 1]^n by
  Bernstein certificates (LibScaleCertG), g_j ≥ 0 by hypothesis ⇒ P ≥ 0. (Putinar-type certificate on a box.)

    sumSG, MultNN, region_sound, region_scaled_sound (rational multipliers), region_demo
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ScaleCertG
import lib.PsatzN

namespace LibRegionBox
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast2 LibDegBound LibBernNWrap LibScaleCertG LibPsatzN

/-- Σ σ_j·g_j -/
def sumSG : List PEN → List PEN → PEN
  | [], _ => .c 0
  | _ :: _, [] => .c 0
  | s :: ss, g :: gs => .add (.mul s g) (sumSG ss gs)

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- every multiplier is ≥ 0 at env -/
def MultNN (env : List R) : List PEN → Prop
  | [] => True
  | s :: ss => O.le K.zero (evalEN K env s) ∧ MultNN env ss

theorem sumSG_nn (env : List R) : ∀ (ss gs : List PEN), MultNN K O env ss → GensNNN K O env gs →
    O.le K.zero (evalEN K env (sumSG ss gs))
  | [], _, _, _ => O.le_refl _
  | _ :: _, [], _, _ => O.le_refl _
  | _ :: ss, _ :: gs, ⟨hs, hss⟩, ⟨hg, hgs⟩ => nn_add K O _ _ (O.mul_nonneg _ _ hs hg) (sumSG_nn env ss gs hss hgs)

/-- **Region certificate:** P ≡ Rm + Σ σ_j g_j, Rm ≥ 0, σ_j ≥ 0, g_j ≥ 0 ⇒ P ≥ 0. -/
theorem region_sound (P Rm : PEN) (ss gs : List PEN) (hid : identG P (.add Rm (sumSG ss gs)) = true) (env : List R)
    (hR : O.le K.zero (evalEN K env Rm)) (hs : MultNN K O env ss) (hg : GensNNN K O env gs) :
    O.le K.zero (evalEN K env P) := by
  rw [identG_sound K _ _ hid env]
  exact nn_add K O _ _ hR (sumSG_nn K O env ss gs hs hg)

/-- **Scaled region certificate:** (D + 1)·P ≡ Rm + Σ σ_j g_j ⇒ P ≥ 0 (for rational multipliers). -/
theorem region_scaled_sound (h10 : K.one ≠ K.zero) (D : Nat) (P Rm : PEN) (ss gs : List PEN)
    (hid : identG (.mul (.c (Int.ofNat (D + 1))) P) (.add Rm (sumSG ss gs)) = true) (env : List R)
    (hR : O.le K.zero (evalEN K env Rm)) (hs : MultNN K O env ss) (hg : GensNNN K O env gs) :
    O.le K.zero (evalEN K env P) := by
  have h1 : O.le K.zero (K.mul (castN K (D + 1)) (evalEN K env P)) := region_sound K O _ Rm ss gs hid env hR hs hg
  exact LibBernInterval.cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (LibBernInterval.castN_succ_ne K O h10 D) h1

end

/-- P = 1 − 2x0x1, written as Rm + σ·g with g = 1 − x0 − x1 (the region x0 + x1 ≤ 1), Rm = x0 + x1 − 2x0x1
    (≥ 0 on [0, 1]², Bernstein) and σ = 1. On the whole box P(1, 1) = −1. -/
def Pr : PEN := .add (.add (.add (.v 0) (.v 1)) (.mul (.c (-2)) (.mul (.v 0) (.v 1)))) (.add (.add (.c 1) (.neg (.v 0))) (.neg (.v 1)))
def Rr : PEN := .add (.add (.v 0) (.v 1)) (.mul (.c (-2)) (.mul (.v 0) (.v 1)))
def gr : PEN := .add (.add (.c 1) (.neg (.v 0))) (.neg (.v 1))

theorem pr_id : identG Pr (.add Rr (sumSG [.c 1] [gr])) = true := by decide +kernel
/-- Bernstein coefficients of x0 + x1 − 2x0x1 at degree (1, 1): 0, 1, 1, 0. -/
theorem rr_ok : scaledG 0 Rr (unitGens 2) [(1, [0, 1, 1, 0]), (1, [1, 0, 0, 1])] = true := by decide +kernel

/-- **Example: 0 ≤ P on [0, 1]² ∩ {x0 + x1 ≤ 1}**, where P itself has a negative Bernstein coefficient on the box. -/
theorem region_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (henv : EnvUnit K O [x0, x1]) (hg : O.le K.zero (evalEN K [x0, x1] gr)) : O.le K.zero (evalEN K [x0, x1] Pr) := by
  refine region_sound K O Pr Rr [.c 1] [gr] pr_id [x0, x1] (bern_unit_nG K O h10 2 0 Rr _ rr_ok _ henv) ⟨?_, trivial⟩ ⟨hg, trivial⟩
  show O.le K.zero (K.add K.one K.zero); rw [show K.add K.one K.zero = K.one by lib_ring]; exact LibLCHeat.zero_le_one K O

end LibRegionBox

#print axioms LibRegionBox.sumSG_nn
#print axioms LibRegionBox.region_sound
#print axioms LibRegionBox.region_scaled_sound
#print axioms LibRegionBox.region_demo

#print axioms LibRegionBox.pr_id
#print axioms LibRegionBox.rr_ok
