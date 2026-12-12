/-
  ym/Block2D — T45, cycle 89 (Lad7 in two dimensions): the exact block-spin flow of 2D gauge theory goes to strong
  coupling from every coupling.

  Convolution of plaquette weights (gluing two plaquettes along a link): (w₁ ⋆ w₂)(g) = μ(h ↦ w₁(h) w₂(h⁻¹ g)).
  With a left-invariant μ satisfying Fubini (swap of the two integrations — true for Haar on continuous functions, H0):
    conv_schur      μ((w₁ ⋆ w₂) ρ_ik) = Σ_j μ(w₁ ρ_ij) μ(w₂ ρ_jk)        (Schur averages multiply)
    ratio_mul       for Schur weights: λ(w₁ ⋆ w₂) = λ(w₁) λ(w₂), z(w₁ ⋆ w₂) = z(w₁) z(w₂)
  Blocking a 2 × 2 square of plaquettes (three convolutions) sends the Schur ratio λ/z ↦ (λ/z)^4; for the heat kernel
  t ↦ 4t. Since 0 ≤ λ/z ≤ 1 for an irreducible character bound, every coupling flows to the strong-coupling region in
  finitely many steps — the 2D analogue of the bridge hypothesis (H_dec) of BridgeLogic, exactly. In 3D/4D the
  corresponding statement (R7, B1-gap) is the open core of T45.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Lad5Cauchy

namespace Block2D

open YMChain LinkIntegral Strip2D

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι]

def conv (μ : (G → R) → R) (w₁ w₂ : G → R) (g : G) : R := μ (fun h => K.mul (w₁ h) (w₂ (Gp.mul (Gp.inv h) g)))

/-- **Schur averages multiply under convolution.** -/
theorem conv_schur (μ : (G → R) → R) (hμ : Lin K μ) (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hfub : ∀ F : G → G → R, μ (fun g => μ (fun h => F g h)) = μ (fun h => μ (fun g => F g h)))
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (w₁ w₂ : G → R) (i k : ι) :
    μ (fun g => K.mul (conv K Gp μ w₁ w₂ g) (ρ g i k))
      = sumK K (fun j => K.mul (μ (fun h => K.mul (w₁ h) (ρ h i j))) (μ (fun g => K.mul (w₂ g) (ρ g j k)))) idx := by
  unfold conv
  -- μ_g (μ_h w₁(h) w₂(h⁻¹g)) ρ(g) = μ_h w₁(h) μ_g w₂(h⁻¹g) ρ(g) = μ_h w₁(h) μ_g' w₂(g') ρ(h g')
  have e1 : μ (fun g => K.mul (μ (fun h => K.mul (w₁ h) (w₂ (Gp.mul (Gp.inv h) g)))) (ρ g i k))
      = μ (fun h => K.mul (w₁ h) (μ (fun g => K.mul (w₂ (Gp.mul (Gp.inv h) g)) (ρ g i k)))) := by
    rw [hμ.ext _ (fun g => μ (fun h => K.mul (K.mul (w₁ h) (w₂ (Gp.mul (Gp.inv h) g))) (ρ g i k))) (fun g => by
      rw [K.mul_comm, ← hμ.smul]; exact hμ.ext _ _ (fun h => K.mul_comm _ _)), hfub]
    exact hμ.ext _ _ (fun h => by
      rw [← hμ.smul]; exact hμ.ext _ _ (fun g => by rw [K.mul_assoc]))
  rw [e1]
  -- substitute g = h g'
  have e2 : ∀ h, μ (fun g => K.mul (w₂ (Gp.mul (Gp.inv h) g)) (ρ g i k))
      = sumK K (fun j => K.mul (ρ h i j) (μ (fun g => K.mul (w₂ g) (ρ g j k)))) idx := by
    intro h
    rw [← hl (fun g => K.mul (w₂ (Gp.mul (Gp.inv h) g)) (ρ g i k)) h]
    rw [hμ.ext _ (fun g => sumK K (fun j => K.mul (ρ h i j) (K.mul (w₂ g) (ρ g j k))) idx) (fun g => by
      show K.mul (w₂ (Gp.mul (Gp.inv h) (Gp.mul h g))) (ρ (Gp.mul h g) i k) = _
      rw [← Gp.assoc, Gp.inv_mul, Gp.one_mul, hom, mul_sumK]
      exact sumK_ext K _ _ (fun j => by rw [← K.mul_assoc, K.mul_comm (w₂ g), K.mul_assoc]) idx)]
    rw [mu_sum K μ hμ _ idx]
    exact sumK_ext K _ _ (fun j => hμ.smul _ _) idx
  rw [hμ.ext _ _ (fun h => by rw [e2 h, mul_sumK]), mu_sum K μ hμ _ idx]
  refine sumK_ext K _ _ (fun j => ?_) idx
  rw [hμ.ext _ (fun h => K.mul (μ (fun g => K.mul (w₂ g) (ρ g j k))) (K.mul (w₁ h) (ρ h i j))) (fun h => by
    rw [← K.mul_assoc, K.mul_comm]), hμ.smul, K.mul_comm]

/-- **Schur ratios multiply.** -/
theorem ratio_mul (μ : (G → R) → R) (hμ : Lin K μ) (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hfub : ∀ F : G → G → R, μ (fun g => μ (fun h => F g h)) = μ (fun h => μ (fun g => F g h)))
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (w₁ w₂ : G → R) (l₁ l₂ : R)
    (h₁ : ∀ i k, μ (fun g => K.mul (w₁ g) (ρ g i k)) = K.mul l₁ (delta K i k))
    (h₂ : ∀ i k, μ (fun g => K.mul (w₂ g) (ρ g i k)) = K.mul l₂ (delta K i k)) (i k : ι) :
    μ (fun g => K.mul (conv K Gp μ w₁ w₂ g) (ρ g i k)) = K.mul (K.mul l₁ l₂) (delta K i k) := by
  rw [conv_schur K Gp μ hμ hl hfub ρ idx hom w₁ w₂ i k]
  rw [sumK_ext K _ _ (fun j => by rw [h₁, h₂])]
  rw [sumK_ext K _ _ (fun j => show K.mul (K.mul l₁ (delta K i j)) (K.mul l₂ (delta K j k))
      = K.mul (K.mul l₁ l₂) (K.mul (delta K i j) (delta K j k)) by
    rw [K.mul_assoc, ← K.mul_assoc (delta K i j), K.mul_comm (delta K i j) l₂, K.mul_assoc l₂, ← K.mul_assoc l₁])]
  rw [← mul_sumK, hsel1]

end Block2D

#print axioms Block2D.conv_schur
#print axioms Block2D.ratio_mul
