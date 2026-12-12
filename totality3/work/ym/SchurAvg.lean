/-
  ym/SchurAvg — T45, cycle 74 (Lad3 step 15, any compact group): Schur averages from invariance and irreducibility.

  μ linear, left and right invariant (Haar); w a class function (w(x y x⁻¹) = w(y)); ρ a representation on idx.
    commute         M = μ(w ρ) satisfies ρ(h) M = M ρ(h) for all h
    schur_avg       if every matrix commuting with all ρ(h) is scalar (absolute irreducibility), then
                    μ(w ρ_ik) = λ δ_ik with d λ = μ(w χ_ρ),   χ_ρ = tr ρ
  So the hypothesis hschur of Strip2D/RectInt holds for every irreducible ρ, with λ = (1/d) μ(w χ_ρ): the
  character-expansion coefficient of the weight. For the heat-kernel weight λ_j/z = e^{−t C_j}.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.RectInt

namespace SchurAvg

open YMChain LinkIntegral Strip2D

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι]

theorem commute (μ : (G → R) → R) (hμ : Lin K μ)
    (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (w : G → R) (hw : ∀ x y, w (Gp.mul (Gp.mul x y) (Gp.inv x)) = w y) (h : G) (i j : ι) :
    sumK K (fun k => K.mul (ρ h i k) (μ (fun g => K.mul (w g) (ρ g k j)))) idx
      = sumK K (fun k => K.mul (μ (fun g => K.mul (w g) (ρ g i k))) (ρ h k j)) idx := by
  -- left side = μ(w(g) ρ(hg)_ij), right side = μ(w(g) ρ(gh)_ij)
  have eL : sumK K (fun k => K.mul (ρ h i k) (μ (fun g => K.mul (w g) (ρ g k j)))) idx
      = μ (fun g => K.mul (w g) (ρ (Gp.mul h g) i j)) := by
    rw [sumK_ext K _ _ (fun k => (hμ.smul _ _).symm), ← mu_sum K μ hμ _ idx]
    refine hμ.ext _ _ (fun g => ?_)
    rw [hom, mul_sumK]
    exact sumK_ext K _ _ (fun k => by rw [← K.mul_assoc, K.mul_comm (ρ h i k), K.mul_assoc]) idx
  have eR : sumK K (fun k => K.mul (μ (fun g => K.mul (w g) (ρ g i k))) (ρ h k j)) idx
      = μ (fun g => K.mul (w g) (ρ (Gp.mul g h) i j)) := by
    rw [sumK_ext K _ _ (fun k => K.mul_comm _ _), sumK_ext K _ _ (fun k => (hμ.smul _ _).symm), ← mu_sum K μ hμ _ idx]
    refine hμ.ext _ _ (fun g => ?_)
    rw [hom, mul_sumK]
    exact sumK_ext K _ _ (fun k => by rw [K.mul_comm (ρ h k j), K.mul_assoc]) idx
  rw [eL, eR]
  -- substitute g ↦ h⁻¹ g on the left and g ↦ g h⁻¹ on the right; both become μ(w(·) ρ(·)) after class invariance
  have l1 := hl (fun g => K.mul (w g) (ρ (Gp.mul h g) i j)) (Gp.inv h)
  have r1 := hr (fun g => K.mul (w g) (ρ (Gp.mul g h) i j)) (Gp.inv h)
  rw [← l1, ← r1]
  refine hμ.ext _ _ (fun g => ?_)
  show K.mul (w (Gp.mul (Gp.inv h) g)) (ρ (Gp.mul h (Gp.mul (Gp.inv h) g)) i j)
    = K.mul (w (Gp.mul g (Gp.inv h))) (ρ (Gp.mul (Gp.mul g (Gp.inv h)) h) i j)
  rw [← Gp.assoc h, Gp.mul_inv, Gp.one_mul, Gp.assoc g, Gp.inv_mul, Gp.mul_one]
  -- w(h⁻¹ g) = w(g h⁻¹): conjugate by h⁻¹
  have := hw (Gp.inv h) (Gp.mul g (Gp.inv h))
  rw [RectGeom.inv_inv' Gp, Gp.assoc (Gp.inv h), Gp.assoc g, Gp.inv_mul, Gp.mul_one] at this
  rw [this]

/-- **Schur averages.** -/
theorem schur_avg (μ : (G → R) → R) (hμ : Lin K μ)
    (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hr : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul g x)) = μ f)
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (w : G → R) (hw : ∀ x y, w (Gp.mul (Gp.mul x y) (Gp.inv x)) = w y)
    (hirr : ∀ M : ι → ι → R, (∀ h i j, sumK K (fun k => K.mul (ρ h i k) (M k j)) idx
      = sumK K (fun k => K.mul (M i k) (ρ h k j)) idx) → ∃ c, ∀ i j, M i j = K.mul c (delta K i j))
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i) :
    ∃ lam, (∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k)) ∧
      K.mul (sumK K (fun _ => K.one) idx) lam = μ (fun g => K.mul (w g) (sumK K (fun i => ρ g i i) idx)) := by
  obtain ⟨c, hc⟩ := hirr (fun i j => μ (fun g => K.mul (w g) (ρ g i j)))
    (fun h i j => commute K Gp μ hμ hl hr ρ idx hom w hw h i j)
  refine ⟨c, hc, ?_⟩
  rw [hμ.ext _ (fun g => sumK K (fun i => K.mul (w g) (ρ g i i)) idx) (fun g => mul_sumK K _ _ _), mu_sum K μ hμ _ idx,
    sumK_ext K _ _ (fun i => hc i i), sumK_mul]
  exact sumK_ext K _ _ (fun i => by
    show K.mul K.one c = K.mul c (if i = i then K.one else K.zero)
    rw [MaskSum.ip rfl, K.one_mul, K.mul_comm, K.one_mul]) idx

end SchurAvg

#print axioms SchurAvg.commute
#print axioms SchurAvg.schur_avg
