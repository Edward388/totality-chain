/-
  ym/CharOrthH — T45, cycle 75 (Lad3 step 16, any compact group): orthogonality of matrix coefficients and characters.

  μ linear, normalised, left invariant; ρ on idx, σ on idx' representations (index-sum homomorphisms, ρ(1) = I).
    M b c i j := μ(g ↦ ρ(g)_ib σ(g⁻¹)_cj)
    intertw        Σ_k ρ(h)_ik M b c k j = Σ_k M b c i k σ(h)_kj
    orth_ineq      if the only intertwiner from σ to ρ is 0 (inequivalent irreducibles): μ(χ_ρ · χ_σ ∘ inv) = 0
    trace_M        Σ_i M b c i i = δ_cb          (σ = ρ)
    orth_eq        if σ = ρ has scalar commutant and d = dim ρ is cancellable: μ(χ_ρ · χ_ρ ∘ inv) = 1
  With real characters (χ(g⁻¹) = χ(g), true for SU(2)) a weight w = Σ_j a_j χ_j has μ(w χ_k) = a_k; with SchurAvg,
  λ_k d_k = a_k and z = μ(w) = a_0 — the exact 2D solution in terms of the character coefficients.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SchurAvg

namespace CharOrthH

open YMChain LinkIntegral Strip2D

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G)
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

def Mco (μ : (G → R) → R) (ρ : G → ι → ι → R) (σ : G → κ → κ → R) (b : ι) (c : κ) (i : ι) (j : κ) : R :=
  μ (fun g => K.mul (ρ g i b) (σ (Gp.inv g) c j))

theorem inv_mul_inv (h g : G) : Gp.inv (Gp.mul (Gp.inv h) g) = Gp.mul (Gp.inv g) h := by
  rw [RectGeom.inv_mul_rev, RectGeom.inv_inv']

theorem intertw (μ : (G → R) → R) (hμ : Lin K μ) (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (ρ : G → ι → ι → R) (idx : List ι) (σ : G → κ → κ → R) (idx' : List κ)
    (homρ : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (homσ : ∀ g h i j, σ (Gp.mul g h) i j = sumK K (fun k => K.mul (σ g i k) (σ h k j)) idx')
    (b : ι) (c : κ) (h : G) (i : ι) (j : κ) :
    sumK K (fun k => K.mul (ρ h i k) (Mco K Gp μ ρ σ b c k j)) idx
      = sumK K (fun k => K.mul (Mco K Gp μ ρ σ b c i k) (σ h k j)) idx' := by
  unfold Mco
  rw [sumK_ext K _ _ (fun k => (hμ.smul _ _).symm), ← mu_sum K μ hμ _ idx,
    sumK_ext K _ _ (fun k => K.mul_comm (μ _) (σ h k j)), sumK_ext K _ _ (fun k => (hμ.smul _ _).symm), ← mu_sum K μ hμ _ idx']
  -- left: μ(ρ(hg)_ib σ(g⁻¹)_cj);  substitute g ↦ h⁻¹ g
  rw [← hl _ (Gp.inv h)]
  refine hμ.ext _ _ (fun g => ?_)
  show sumK K (fun k => K.mul (ρ h i k) (K.mul (ρ (Gp.mul (Gp.inv h) g) k b) (σ (Gp.inv (Gp.mul (Gp.inv h) g)) c j))) idx
    = sumK K (fun k => K.mul (σ h k j) (K.mul (ρ g i b) (σ (Gp.inv g) c k))) idx'
  rw [inv_mul_inv Gp, homσ]
  have e : sumK K (fun k => K.mul (ρ h i k) (K.mul (ρ (Gp.mul (Gp.inv h) g) k b)
      (sumK K (fun k' => K.mul (σ (Gp.inv g) c k') (σ h k' j)) idx'))) idx
      = K.mul (ρ (Gp.mul h (Gp.mul (Gp.inv h) g)) i b) (sumK K (fun k' => K.mul (σ (Gp.inv g) c k') (σ h k' j)) idx') := by
    rw [homρ h, sumK_mul]
    exact sumK_ext K _ _ (fun k => by rw [K.mul_assoc]) idx
  rw [e, ← Gp.assoc, Gp.mul_inv, Gp.one_mul, mul_sumK]
  exact sumK_ext K _ _ (fun k => by rw [← K.mul_assoc, K.mul_comm (σ h k j)]) idx'

/-- **Inequivalent irreducibles: characters are orthogonal.** -/
theorem orth_ineq (μ : (G → R) → R) (hμ : Lin K μ) (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (ρ : G → ι → ι → R) (idx : List ι) (σ : G → κ → κ → R) (idx' : List κ)
    (homρ : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (homσ : ∀ g h i j, σ (Gp.mul g h) i j = sumK K (fun k => K.mul (σ g i k) (σ h k j)) idx')
    (hinq : ∀ M : ι → κ → R, (∀ h i j, sumK K (fun k => K.mul (ρ h i k) (M k j)) idx
      = sumK K (fun k => K.mul (M i k) (σ h k j)) idx') → ∀ i j, M i j = K.zero) :
    μ (fun g => K.mul (sumK K (fun i => ρ g i i) idx) (sumK K (fun c => σ (Gp.inv g) c c) idx')) = K.zero := by
  have hz : ∀ b c, ∀ i j, Mco K Gp μ ρ σ b c i j = K.zero := fun b c =>
    hinq _ (fun h i j => intertw K Gp μ hμ hl ρ idx σ idx' homρ homσ b c h i j)
  rw [hμ.ext _ (fun g => sumK K (fun i => sumK K (fun c => K.mul (ρ g i i) (σ (Gp.inv g) c c)) idx') idx)
    (fun g => by rw [sumK_mul]; exact sumK_ext K _ _ (fun i => mul_sumK K _ _ _) idx),
    mu_sum K μ hμ _ idx]
  refine (sumK_ext K _ _ (fun i => ?_) idx).trans (MaskSum.sum_zero K _)
  rw [mu_sum K μ hμ _ idx']
  exact (sumK_ext K _ _ (fun c => hz i c i c) idx').trans (MaskSum.sum_zero K _)

/-- **Trace of the averaged matrix unit** (σ = ρ). -/
theorem trace_M (μ : (G → R) → R) (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one)
    (ρ : G → ι → ι → R) (idx : List ι)
    (homρ : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j) (b c : ι) :
    sumK K (fun i => Mco K Gp μ ρ ρ b c i i) idx = delta K c b := by
  unfold Mco
  rw [← mu_sum K μ hμ _ idx]
  rw [hμ.ext _ (fun _ => delta K c b) (fun g => by
    rw [← hone c b, ← Gp.inv_mul g, homρ]
    exact sumK_ext K _ _ (fun i => K.mul_comm _ _) idx)]
  exact Sites.mu_const K μ hμ hμ1 _

/-- **Normalisation of an irreducible character.** -/
theorem orth_eq (O : ORing K) (μ : (G → R) → R) (hμ : Lin K μ) (hμ1 : μ (fun _ => K.one) = K.one)
    (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (ρ : G → ι → ι → R) (idx : List ι)
    (homρ : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hone : ∀ i j, ρ Gp.one i j = delta K i j)
    (hirr : ∀ M : ι → ι → R, (∀ h i j, sumK K (fun k => K.mul (ρ h i k) (M k j)) idx
      = sumK K (fun k => K.mul (M i k) (ρ h k j)) idx) → ∃ c, ∀ i j, M i j = K.mul c (delta K i j))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (hd0 : O.le K.zero (sumK K (fun _ => K.one) idx)) (hdne : sumK K (fun _ => K.one) idx ≠ K.zero)
    (hdiag : ∀ i : ι, delta K i i = K.one) :
    μ (fun g => K.mul (sumK K (fun i => ρ g i i) idx) (sumK K (fun b => ρ (Gp.inv g) b b) idx)) = K.one := by
  let d := sumK K (fun _ => K.one) idx
  have key : ∀ b c i j, K.mul d (Mco K Gp μ ρ ρ b c i j) = K.mul (delta K c b) (delta K i j) := by
    intro b c i j
    obtain ⟨s, hs⟩ := hirr _ (fun h i j => intertw K Gp μ hμ hl ρ idx ρ idx homρ homρ b c h i j)
    have tr := trace_M K Gp μ hμ hμ1 ρ idx homρ hone b c
    rw [sumK_ext K _ _ (fun i => by rw [hs i i, hdiag]) idx, ← mul_sumK] at tr
    rw [hs, ← K.mul_assoc, K.mul_comm d s, tr]
  have e1 : μ (fun g => K.mul (sumK K (fun i => ρ g i i) idx) (sumK K (fun b => ρ (Gp.inv g) b b) idx))
      = sumK K (fun i => sumK K (fun b => Mco K Gp μ ρ ρ i b i b) idx) idx := by
    rw [hμ.ext _ (fun g => sumK K (fun i => sumK K (fun b => K.mul (ρ g i i) (ρ (Gp.inv g) b b)) idx) idx)
      (fun g => by rw [sumK_mul]; exact sumK_ext K _ _ (fun i => mul_sumK K _ _ _) idx), mu_sum K μ hμ _ idx]
    exact sumK_ext K _ _ (fun i => mu_sum K μ hμ _ idx) idx
  rw [e1]
  let X := sumK K (fun i => sumK K (fun b => Mco K Gp μ ρ ρ i b i b) idx) idx
  have hX : K.mul d X = d := by
    show K.mul d (sumK K _ idx) = d
    rw [mul_sumK]
    refine (sumK_ext K _ _ (fun i => ?_) idx)
    rw [mul_sumK, sumK_ext K _ _ (fun b => key i b i b)]
    -- Σ_b δ_bi δ_ib = δ_ii = 1
    rw [sumK_ext K _ _ (fun b => K.mul_comm (delta K b i) (delta K i b))]
    have := hsel1 i (fun b => delta K b i)
    rw [this, hdiag]
  -- cancel d
  have a1 : O.le (K.mul X d) (K.mul K.one d) := by rw [K.mul_comm X, hX, K.one_mul]; exact O.le_refl _
  have a2 : O.le (K.mul K.one d) (K.mul X d) := by rw [K.mul_comm X, hX, K.one_mul]; exact O.le_refl _
  exact O.le_antisymm _ _ (O.pos_cancel _ _ _ hd0 hdne a1) (O.pos_cancel _ _ _ hd0 hdne a2)

end CharOrthH

#print axioms CharOrthH.intertw
#print axioms CharOrthH.orth_ineq
#print axioms CharOrthH.trace_M
#print axioms CharOrthH.orth_eq
