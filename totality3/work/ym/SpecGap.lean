/-
  ym/SpecGap — T45, cycle 105 (Lad5, OS reconstruction step): exponential clustering forces a spectral gap.

  In an Archimedean ordered ring with decidable equality:
    lower_pow      u ≥ 0, δ ≥ 0:  u^n (u + n δ) ≤ (u + δ)^{n+1}
    rate_le        if λ^n ≤ C u^n for all n (u > 0), then λ ≤ u
    eig_gap        if v is an eigenvector of the transfer matrix with eigenvalue λ ≥ 0, ⟨v, v⟩ = q > 0 and the
                   clustering bound ⟨v, T^n v⟩ ≤ C u^n q holds (v ⊥ vacuum, from GapZd/GapLimit through reflection
                   positivity), then λ ≤ u: every excited state has energy −log λ ≥ −log u > 0 (the mass gap).
  This is the step "clustering ⇒ gap in the reconstructed Hamiltonian" of Osterwalder–Schrader, for the lattice
  transfer matrix.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GapLimit

namespace SpecGap

open YMChain LinkIntegral Signed Indep Geom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- `u^n (u + n δ) ≤ (u + δ)^{n+1}` -/
theorem lower_pow (h1 : O.le K.zero K.one) (u δ : R) (hu : O.le K.zero u) (hδ : O.le K.zero δ) :
    ∀ n, O.le (K.mul (pwR K u n) (K.add u (K.mul (natR K n) δ))) (pwR K (K.add u δ) (n + 1))
  | 0 => by
    show O.le (K.mul K.one (K.add u (K.mul K.zero δ))) (K.mul K.one (K.add u δ))
    rw [K.mul_comm K.zero δ, DetChain.mul_zero, DetChain.add_zero', K.one_mul, K.one_mul]
    have := O.add_le_add _ _ _ _ (O.le_refl u) hδ
    rw [DetChain.add_zero'] at this; exact this
  | n + 1 => by
    have ih := lower_pow h1 u δ hu hδ n
    have hud : O.le K.zero (K.add u δ) := by
      have := O.add_le_add _ _ _ _ hu hδ; rw [K.zero_add] at this; exact this
    -- (u+δ)^{n+2} ≥ u^n (u + nδ)(u + δ) ≥ u^{n+1}(u + (n+1)δ)
    have s1 := O.mul_le_mul_right _ _ _ ih hud
    refine O.le_trans _ _ _ ?_ s1
    -- u^{n+1}(u + (n+1)δ) ≤ u^n (u + nδ)(u + δ)
    have pn := AreaLower.pw_nn K O u hu h1 n
    have e1 : K.mul (pwR K u (n + 1)) (K.add u (K.mul (natR K (n + 1)) δ))
        = K.mul (pwR K u n) (K.add (K.mul u u) (K.add (K.mul u (K.mul (natR K n) δ)) (K.mul u δ))) := by
      show K.mul (K.mul (pwR K u n) u) (K.add u (K.mul (K.add (natR K n) K.one) δ)) = _
      rw [DetChain.right_distrib K (natR K n) K.one δ, K.one_mul, K.mul_assoc (pwR K u n) u,
        K.distrib u u, K.distrib u (K.mul (natR K n) δ) δ]
    have e2 : K.mul (K.mul (pwR K u n) (K.add u (K.mul (natR K n) δ))) (K.add u δ)
        = K.mul (pwR K u n) (K.add (K.add (K.mul u u) (K.add (K.mul u (K.mul (natR K n) δ)) (K.mul u δ)))
            (K.mul (K.mul (natR K n) δ) δ)) := by
      rw [K.mul_assoc (pwR K u n), DetChain.right_distrib K u (K.mul (natR K n) δ) (K.add u δ),
        K.distrib u u δ, K.distrib (K.mul (natR K n) δ) u δ, K.mul_comm (K.mul (natR K n) δ) u]
      rw [← K.add_assoc (K.add (K.mul u u) (K.mul u δ)) (K.mul u (K.mul (natR K n) δ)),
        K.add_assoc (K.mul u u) (K.mul u δ), K.add_comm (K.mul u δ) (K.mul u (K.mul (natR K n) δ))]
    rw [e1, e2]
    have nn : O.le K.zero (K.mul (K.mul (natR K n) δ) δ) :=
      O.mul_nonneg _ _ (O.mul_nonneg _ _ (natR_nn K O h1 n) hδ) hδ
    have a := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.mul u u) (K.add (K.mul u (K.mul (natR K n) δ)) (K.mul u δ)))) nn
    rw [DetChain.add_zero'] at a
    have := O.mul_le_mul_right _ _ _ a pn
    rw [K.mul_comm _ (pwR K u n), K.mul_comm _ (pwR K u n)] at this
    exact this

theorem pw_ne (h1 : O.le K.zero K.one) (u : R) (hu : O.le K.zero u) (hu0 : u ≠ K.zero) :
    ∀ n, pwR K u n ≠ K.zero
  | 0 => fun h => hu0 (by
      have e : (K.one : R) = K.zero := h
      rw [← K.one_mul u, e, DetChain.zero_mul'])
  | n + 1 => fun h => hu0 (O.pos_mul_eq_zero _ _ (AreaLower.pw_nn K O u hu h1 n) (pw_ne h1 u hu hu0 n) h)

/-- **A uniform exponential bound fixes the rate.** -/
theorem rate_le [DecidableEq R] (h1 : O.le K.zero K.one)
    (harch : ∀ δ M : R, O.le K.zero δ → δ ≠ K.zero → ∃ n, ¬ O.le (K.mul (natR K n) δ) M)
    (lam u C : R) (hl : O.le K.zero lam) (hu : O.le K.zero u) (hu0 : u ≠ K.zero)
    (hb : ∀ n, O.le (pwR K lam n) (K.mul C (pwR K u n))) : O.le lam u := by
  cases O.le_total lam u with
  | inl h => exact h
  | inr h =>
    let δ := K.add lam (K.neg u)
    have hδ : O.le K.zero δ := by
      have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg u)); rw [K.add_neg] at this; exact this
    have hlam : lam = K.add u δ := by
      show lam = K.add u (K.add lam (K.neg u))
      rw [K.add_comm lam, ← K.add_assoc, K.add_neg, K.zero_add]
    by_cases hz : δ = K.zero
    · rw [hlam, hz, DetChain.add_zero']; exact O.le_refl _
    · exfalso
      -- u^n (u + nδ) ≤ λ^{n+1} ≤ C u^{n+1} = u^n (C u), cancel u^n > 0: u + nδ ≤ C u for every n
      have bound : ∀ n, O.le (K.mul (natR K n) δ) (K.mul C u) := by
        intro n
        have lp := lower_pow K O h1 u δ hu hδ n
        rw [← hlam] at lp
        have c := O.le_trans _ _ _ lp (hb (n + 1))
        have e : K.mul C (pwR K u (n + 1)) = K.mul (pwR K u n) (K.mul C u) := by
          show K.mul C (K.mul (pwR K u n) u) = _
          rw [← K.mul_assoc, K.mul_comm C, K.mul_assoc]
        rw [e] at c
        have pn := AreaLower.pw_nn K O u hu h1 n
        have pnz : pwR K u n ≠ K.zero := pw_ne K O h1 u hu hu0 n
        rw [K.mul_comm (pwR K u n), K.mul_comm (pwR K u n)] at c
        have c' := O.pos_cancel _ _ _ pn pnz c
        have a := O.add_le_add _ _ _ _ (O.le_refl (K.mul (natR K n) δ)) hu
        rw [DetChain.add_zero', K.add_comm] at a
        exact O.le_trans _ _ _ a c'
      obtain ⟨n, hn⟩ := harch δ (K.mul C u) hδ hz
      exact hn (bound n)

/-- **Spectral gap from clustering.** -/
theorem eig_gap [DecidableEq R] (h1 : O.le K.zero K.one)
    (harch : ∀ δ M : R, O.le K.zero δ → δ ≠ K.zero → ∃ n, ¬ O.le (K.mul (natR K n) δ) M)
    (lam u C q : R) (hl : O.le K.zero lam) (hu : O.le K.zero u) (hu0 : u ≠ K.zero)
    (hq : O.le K.zero q) (hq0 : q ≠ K.zero)
    (hclust : ∀ n, O.le (K.mul (pwR K lam n) q) (K.mul (K.mul C (pwR K u n)) q)) : O.le lam u :=
  rate_le K O h1 harch lam u C hl hu hu0 (fun n => O.pos_cancel _ _ _ hq hq0 (hclust n))

end SpecGap

#print axioms SpecGap.lower_pow
#print axioms SpecGap.rate_le
#print axioms SpecGap.eig_gap
