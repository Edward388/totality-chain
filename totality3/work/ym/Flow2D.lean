/-
  ym/Flow2D — T45, cycle 96 (Lad7 in 2D, step 2): the iterated block flow reaches any strong-coupling threshold.

    blockIt        k-fold 2 × 2 blocking of a plaquette weight: w ↦ (w ⋆ w) ⋆ (w ⋆ w)
    blockIt_schur  if μ(w ρ_ik) = λ δ_ik then μ(blockIt k w · ρ_ik) = λ^{4^k} δ_ik
    bernoulli      0 ≤ r, r(1 + δ) ≤ 1, 0 ≤ δ  ⇒  r^N (1 + N δ) ≤ 1
    flow_reaches   so after k blockings the Schur ratio r^{4^k} satisfies r^{4^k}(1 + 4^k δ) ≤ 1: for any strong-coupling
                   threshold u0, the k with 4^k δ u0 ≥ 1 − u0 brings the effective coupling below u0.
  The 2D bridge (L7 in two dimensions) with explicit step count, from Block2D.ratio_mul.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CenterExp

namespace Flow2D

open YMChain LinkIntegral Strip2D Block2D Indep Geom

variable {R : Type} (K : DetChain.CRing R) {G : Type} (Gp : Grp G) {ι : Type} [DecidableEq ι]

def blockIt (μ : (G → R) → R) (w : G → R) : Nat → G → R
  | 0 => w
  | k + 1 => let v := blockIt μ w k; conv K Gp μ (conv K Gp μ v v) (conv K Gp μ v v)

theorem four_mul (n : Nat) : n * 4 = n + n + n + n := by
  rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one]

/-- **Iterated blocking raises the Schur ratio to the power 4^k.** -/
theorem blockIt_schur (μ : (G → R) → R) (hμ : Lin K μ) (hl : ∀ (f : G → R) (x : G), μ (fun g => f (Gp.mul x g)) = μ f)
    (hfub : ∀ F : G → G → R, μ (fun g => μ (fun h => F g h)) = μ (fun h => μ (fun g => F g h)))
    (ρ : G → ι → ι → R) (idx : List ι)
    (hom : ∀ g h i j, ρ (Gp.mul g h) i j = sumK K (fun k => K.mul (ρ g i k) (ρ h k j)) idx)
    (hsel1 : ∀ (i : ι) (x : ι → R), sumK K (fun k => K.mul (delta K i k) (x k)) idx = x i)
    (w : G → R) (lam : R) (hw : ∀ i k, μ (fun g => K.mul (w g) (ρ g i k)) = K.mul lam (delta K i k)) :
    ∀ n i k, μ (fun g => K.mul (blockIt K Gp μ w n g) (ρ g i k)) = K.mul (pwR K lam (4 ^ n)) (delta K i k)
  | 0, i, k => by
    show μ (fun g => K.mul (w g) (ρ g i k)) = K.mul (K.mul K.one lam) (delta K i k)
    rw [hw, K.one_mul]
  | n + 1, i, k => by
    have ih := blockIt_schur μ hμ hl hfub ρ idx hom hsel1 w lam hw n
    have c1 := ratio_mul K Gp μ hμ hl hfub ρ idx hom hsel1 (blockIt K Gp μ w n) (blockIt K Gp μ w n) _ _ ih ih
    have c2 := ratio_mul K Gp μ hμ hl hfub ρ idx hom hsel1 _ _ _ _ c1 c1 i k
    show μ (fun g => K.mul (conv K Gp μ (conv K Gp μ (blockIt K Gp μ w n) (blockIt K Gp μ w n))
      (conv K Gp μ (blockIt K Gp μ w n) (blockIt K Gp μ w n)) g) (ρ g i k)) = _
    rw [c2]
    show _ = K.mul (pwR K lam (4 ^ n * 4)) (delta K i k)
    rw [four_mul, GKS.pwR_add, GKS.pwR_add, GKS.pwR_add]
    congr 1
    rw [← K.mul_assoc (K.mul (pwR K lam (4 ^ n)) (pwR K lam (4 ^ n))) (pwR K lam (4 ^ n)) (pwR K lam (4 ^ n))]

/-- **Bernoulli's inequality for a contraction.** -/
theorem bernoulli (O : ORing K) (h1 : O.le K.zero K.one) (r δ : R) (hr : O.le K.zero r) (hδ : O.le K.zero δ)
    (hrd : O.le (K.mul r (K.add K.one δ)) K.one) :
    ∀ N, O.le (K.mul (pwR K r N) (K.add K.one (K.mul (natR K N) δ))) K.one
  | 0 => by
    show O.le (K.mul K.one (K.add K.one (K.mul K.zero δ))) K.one
    rw [K.one_mul, K.mul_comm, DetChain.mul_zero, DetChain.add_zero']
    exact O.le_refl _
  | N + 1 => by
    -- r^{N+1}(1 + (N+1)δ) ≤ r^{N+1}(1 + Nδ)(1 + δ) = [r^N(1 + Nδ)] [r(1 + δ)] ≤ 1
    have ih := bernoulli O h1 r δ hr hδ hrd N
    have hpN : O.le K.zero (pwR K r N) := AreaLower.pw_nn K O r hr h1 N
    have hNd : O.le K.zero (K.mul (natR K N) δ) := O.mul_nonneg _ _ (natR_nn K O h1 N) hδ
    -- (1 + Nδ)(1 + δ) = 1 + (N+1)δ + Nδ²  ≥ 1 + (N+1)δ
    have expand : K.mul (K.add K.one (K.mul (natR K N) δ)) (K.add K.one δ)
        = K.add (K.add K.one (K.mul (natR K (N + 1)) δ)) (K.mul (K.mul (natR K N) δ) δ) := by
      show _ = K.add (K.add K.one (K.mul (K.add (natR K N) K.one) δ)) (K.mul (K.mul (natR K N) δ) δ)
      let A := K.mul (natR K N) δ
      have l1 : K.mul (K.add K.one A) (K.add K.one δ) = K.add (K.add K.one δ) (K.add A (K.mul A δ)) := by
        rw [DetChain.right_distrib K K.one A (K.add K.one δ), K.one_mul, K.distrib A K.one δ,
          K.mul_comm A K.one, K.one_mul]
      have r1 : K.mul (K.add (natR K N) K.one) δ = K.add A δ := by
        rw [DetChain.right_distrib K (natR K N) K.one δ, K.one_mul]
      rw [l1, r1, K.add_assoc, K.add_assoc, K.add_assoc, ← K.add_assoc δ, K.add_comm δ A, K.add_assoc A]
    have ge : O.le (K.add K.one (K.mul (natR K (N + 1)) δ))
        (K.mul (K.add K.one (K.mul (natR K N) δ)) (K.add K.one δ)) := by
      rw [expand]
      have := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.mul (natR K (N + 1)) δ))) (O.mul_nonneg _ _ hNd hδ)
      rw [DetChain.add_zero'] at this; exact this
    have hpN1 : O.le K.zero (pwR K r (N + 1)) := AreaLower.pw_nn K O r hr h1 (N + 1)
    have s1 := O.mul_le_mul_right _ _ _ ge hpN1
    rw [K.mul_comm _ (pwR K r (N + 1)), K.mul_comm _ (pwR K r (N + 1))] at s1
    refine O.le_trans _ _ _ s1 ?_
    -- r^{N+1} (1+Nδ)(1+δ) = [r^N (1+Nδ)] [r (1+δ)]
    have eq : K.mul (pwR K r (N + 1)) (K.mul (K.add K.one (K.mul (natR K N) δ)) (K.add K.one δ))
        = K.mul (K.mul (pwR K r N) (K.add K.one (K.mul (natR K N) δ))) (K.mul r (K.add K.one δ)) := by
      show K.mul (K.mul (pwR K r N) r) _ = _
      rw [K.mul_assoc, K.mul_assoc, ← K.mul_assoc r, K.mul_comm r (K.add K.one _), K.mul_assoc]
    rw [eq]
    have hrd0 : O.le K.zero (K.mul r (K.add K.one δ)) := by
      have h1d : O.le K.zero (K.add K.one δ) := by
        have := O.add_le_add _ _ _ _ h1 hδ; rw [K.zero_add] at this; exact this
      exact O.mul_nonneg _ _ hr h1d
    have t1 := O.mul_le_mul_right _ _ _ ih hrd0
    rw [K.one_mul] at t1
    exact O.le_trans _ _ _ t1 hrd

/-- **The 2D block flow reaches strong coupling:** after n blockings the Schur ratio r^{4^n} obeys
  r^{4^n} (1 + 4^n δ) ≤ 1. -/
theorem flow_reaches (O : ORing K) (h1 : O.le K.zero K.one) (r δ : R) (hr : O.le K.zero r) (hδ : O.le K.zero δ)
    (hrd : O.le (K.mul r (K.add K.one δ)) K.one) (n : Nat) :
    O.le (K.mul (pwR K r (4 ^ n)) (K.add K.one (K.mul (natR K (4 ^ n)) δ))) K.one :=
  bernoulli K O h1 r δ hr hδ hrd (4 ^ n)

end Flow2D

#print axioms Flow2D.blockIt_schur
#print axioms Flow2D.bernoulli
#print axioms Flow2D.flow_reaches
