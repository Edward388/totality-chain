/-
  ym/SmallCo — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 3): the comparison with a product of modes is
  needed on the small fields only.
  w is a probability weight, V ≥ 0 a kernel with V ≤ K₀, g a weight of the small fields, 0 ≤ g ≤ 1, with (1 − g) V ≤ η K₀ at either point.
    los_cut    Los c for the weight g w gives Los ((1 + δ)² c) for w, when (n + 1) η K₀^(n+1) ≤ δ T, T the trace for the weight g w
               (ym/SliceCut.loss2 with the whole space as the block)
    los_smco   **so in ym/MeasLoss.los_mc the density σ and the closeness ρ of the kernel are asked for the weight g w only**
  For a slice g is the polynomial weight of ym/PolySg.  The coordinates, σ, ρ and δ are not given here for a slice.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.MeasLoss
import ym.SliceCut

namespace SmallCo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain (Pos)
open GaussSum CellLoss CubeMono PushProd ModeProd SubLoss MeasLoss
open LargeCut (ws)
open SU2Char (cN)
open HolMove (kk)

section
variable {A : Type} (w : A → Q) (l : List A) (V : A → A → Q) (g : A → Q)
variable (w0 : ∀ z, ratO.le ratR.zero (w z)) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (g0 : ∀ z, ratO.le ratR.zero (g z)) (g1 : ∀ z, ratO.le (g z) ratR.one)
variable (W1 : sm ratR w l = ratR.one) (K0 η : Q) (nK : ratO.le ratR.zero K0) (VK : ∀ x y, ratO.le (V x y) K0) (nη : ratO.le ratR.zero η)
  (hl : ∀ x z, ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (g z))) (V x z)) (ratR.mul η K0))
  (hh : ∀ y z, ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (g y))) (V y z)) (ratR.mul η K0))

include w0 V0 g0 g1 W1 nK VK nη hl hh in
/-- **the small fields are enough** -/
theorem los_cut (n : Nat) (c δ : Q) (d0 : ratO.le ratR.zero δ) (h : Los (ws ratR w g) l V n c)
    (hδ : ratO.le (ratR.mul (cN ratR (n + 1)) (ratR.mul η (kk ratR K0 n))) (ratR.mul δ (ModeProd.T (ws ratR w g) l V n))) :
    Los w l V n (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ)) c) := by
  have d1 := UVRec.nn_add ratR ratO _ _ LimLe.one_pos.1 d0
  refine ⟨ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d1 d1) h.1, ?_⟩
  rw [ratR.mul_assoc]
  exact SliceCut.loss2 ratR ratO w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl w l w0 W1 (fun y => y) g g0 g1 hh n c δ h.1 d1 h.2 hδ

include w0 V0 g0 g1 W1 nK VK nη hl hh in
/-- **the comparison with a product on the small fields** -/
theorem los_smco {B₁ B₂ : Type} (w₁ : B₁ → Q) (l₁ : List B₁) (V₁ : B₁ → B₁ → Q) (w₂ : B₂ → Q) (l₂ : List B₂) (V₂ : B₂ → B₂ → Q) (φ : B₁ × B₂ → A)
    (σ : Q) (s0 : ratO.le ratR.zero σ) (n : Nat) (u : Un (ws ratR w g) l V (ww ratR w₁ w₂) (px l₂ l₁) φ σ n)
    (w0₁ : ∀ z, ratO.le ratR.zero (w₁ z)) (w0₂ : ∀ z, ratO.le ratR.zero (w₂ z)) (V0₁ : ∀ x y, ratO.le ratR.zero (V₁ x y)) (V0₂ : ∀ x y, ratO.le ratR.zero (V₂ x y))
    (c ρ : Q) (hc : Pos ratR ratO c) (ρ0 : ratO.le ratR.zero ρ)
    (h1 : ∀ x y, ratO.le (rr ratR V₁ V₂ x y) (ratR.mul c (V (φ x) (φ y)))) (h2 : ∀ x y, ratO.le (ratR.mul c (V (φ x) (φ y))) (ratR.mul ρ (rr ratR V₁ V₂ x y)))
    (R₁ R₂ : Q) (h : Los w₁ l₁ V₁ n R₁) (h' : Los w₂ l₂ V₂ n R₂) (δ : Q) (d0 : ratO.le ratR.zero δ)
    (hδ : ratO.le (ratR.mul (cN ratR (n + 1)) (ratR.mul η (kk ratR K0 n))) (ratR.mul δ (ModeProd.T (ws ratR w g) l V n))) :
    Los w l V n (ratR.mul (ratR.mul (ratR.add ratR.one δ) (ratR.add ratR.one δ))
      (ratR.mul (ratR.mul (ratR.mul σ (sp σ n)) (ratR.mul σ (sp σ n))) (ratR.mul (ratR.mul (kk ratR ρ n) (kk ratR ρ n)) (ratR.mul R₁ R₂)))) :=
  los_cut w l V g w0 V0 g0 g1 W1 K0 η nK VK nη hl hh n _ δ d0
    (los_mc (ws ratR w g) l V w₁ l₁ V₁ w₂ l₂ V₂ φ σ s0 n u (fun z => ratO.mul_nonneg _ _ (g0 z) (w0 z)) V0 w0₁ w0₂ V0₁ V0₂ c ρ hc ρ0 h1 h2 R₁ R₂ h h') hδ
end

end SmallCo
#print axioms SmallCo.los_cut
#print axioms SmallCo.los_smco
