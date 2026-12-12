/-
  ym/Lad5Cauchy — T45, cycle 88 (Lad5 step 7): the uniform infinite-volume Cauchy estimate.

  a k = ⟨O⟩ in the volume after adding the plaquettes y 0, …, y (k−1) (distinct). If each step moves ⟨O⟩ by at most
  κ C u^{sh(y k)} (Lad5.vol_step with the clustering bound of GapZd.gap_Zd, sh = closure shell of the added plaquette
  relative to O), every added plaquette lies outside the K-ball (sh ≥ K), and shells are counted by balls
  (#shell k ≤ s β^k, BallSize + ShellSum.shell_count with β = Dg + 2), then with r = uβ ≤ 1:
    uniform_cauchy     (1 − r) · |⟨O⟩_{final} − ⟨O⟩_{initial}| ≤ κ C s r^K
  independently of the number of added plaquettes. So, at strong coupling (r < 1), ⟨O⟩_Λ is Cauchy as Λ exhausts the
  lattice (any order, any boundary); in a complete field (ℝ, cited) the infinite-volume limit exists.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Geom

namespace Lad5Cauchy

open YMChain LinkIntegral Indep Signed ShellSum Geom Closure InjCount

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_rng_map (g : Nat → R) (y : Nat → Nat) : ∀ n, sumK K (fun k => g (y k)) (rng n) = sumK K g ((rng n).map y)
  | n => (MaskSum.sumK_map K g y (rng n)).symm

/-- **Uniform Cauchy estimate.** -/
theorem uniform_cauchy (h1 : O.le K.zero K.one) (a : Nat → R) (y : Nat → Nat) (n : Nat)
    (κ C u : R) (hκ : O.le K.zero κ) (hC : O.le K.zero C) (hu : O.le K.zero u)
    (sh : Nat → Nat) (Kk N s β : Nat)
    (hstep : ∀ k, k < n → O.le (K.neg (K.mul (K.mul κ C) (pwR K u (sh (y k))))) (K.add (a (k + 1)) (K.neg (a k))) ∧
      O.le (K.add (a (k + 1)) (K.neg (a k))) (K.mul (K.mul κ C) (pwR K u (sh (y k)))))
    (hsh : ∀ k, k < n → Kk ≤ sh (y k) ∧ sh (y k) < N)
    (hcnt : ∀ k, ccount sh k ((rng n).map y) ≤ s * β ^ k)
    (hr1 : O.le (K.mul u (natR K β)) K.one) :
    let r := K.mul u (natR K β)
    let T := K.mul (K.mul (K.mul κ C) (natR K s)) (tail K r Kk N)
    O.le (K.neg T) (K.add (a n) (K.neg (a 0))) ∧ O.le (K.add (a n) (K.neg (a 0))) T ∧
      O.le (K.mul (K.add K.one (K.neg r)) T) (K.mul (K.mul (K.mul κ C) (natR K s)) (pwR K r Kk)) := by
  intro r T
  have tv := tele_var K O a (fun k => K.mul (K.mul κ C) (pwR K u (sh (y k)))) n hstep
  rw [sum_rng_map K (fun z => K.mul (K.mul κ C) (pwR K u (sh z))) y n] at tv
  have hmem : ∀ z, memL z ((rng n).map y) → Kk ≤ sh z ∧ sh z < N := fun z hz => by
    obtain ⟨k, hk, e⟩ := HaarFin.memL_map' y z (rng n) hz
    rw [e]; exact hsh k (mem_rng n k hk)
  have sb := shell_bound K O h1 (K.mul κ C) u (O.mul_nonneg _ _ hκ hC) hu sh Kk N s β ((rng n).map y) hmem hcnt
  refine ⟨O.le_trans _ _ _ (neg_le_neg K O _ _ sb) tv.1, O.le_trans _ _ _ tv.2 sb, ?_⟩
  -- (1 − r) T = (κ C s) ((1 − r) tail) ≤ (κ C s) r^K
  have hr0 : O.le K.zero r := O.mul_nonneg _ _ hu (natR_nn K O h1 β)
  have gt := geom_tail K O h1 r hr0 hr1 Kk N
  have hc : O.le K.zero (K.mul (K.mul κ C) (natR K s)) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hκ hC) (natR_nn K O h1 s)
  have := O.mul_le_mul_right _ _ _ gt hc
  show O.le (K.mul (K.add K.one (K.neg r)) (K.mul (K.mul (K.mul κ C) (natR K s)) (tail K r Kk N))) _
  let c := K.mul (K.mul κ C) (natR K s)
  rw [← K.mul_assoc, K.mul_comm (K.add K.one (K.neg r)) c, K.mul_assoc,
    K.mul_comm c (K.mul (K.add K.one (K.neg r)) (tail K r Kk N)), K.mul_comm c (pwR K r Kk)]
  exact this

end Lad5Cauchy

#print axioms Lad5Cauchy.uniform_cauchy
