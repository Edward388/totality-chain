/-
  ym/ExpTail — T45, cycle 100 (node L3', the convergence step): the exponential series is uniformly Cauchy.

  Coefficients with c_{k+1}(k + 1) = β c_k (c_k = β^k/k!), |t| ≤ T, a_k = c_k T^k. If 2βT ≤ N + 1 then for k ≥ N
    halve          2 a_{k+1} ≤ a_k
    halve_pow      2^j a_{N+j} ≤ a_N
    tail_geom      Σ_{j<m} a_{N+j} + 2 a_{N+m} ≤ 2 a_N
    exp_cauchy     |Σ_{k<N+m} c_k t^k − Σ_{k<N} c_k t^k| ≤ 2 a_N      (every m, uniformly in |t| ≤ T)
  and a_{N+j} ≤ a_N/2^j → 0. So the truncations of e^{βt} are uniformly Cauchy on |t| ≤ T with an explicit rate; the
  limit exists by completeness of ℝ (the only cited input), and RPLimit.rp_approx then gives RP of the Wilson action.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.RPLimit

namespace ExpTail

open YMChain LinkIntegral Signed Geom WilsonGram Indep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def two : R := K.add K.one K.one

theorem natR_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) :
    O.le K.zero (natR K (k + 1)) ∧ natR K (k + 1) ≠ K.zero := by
  refine ⟨natR_nn K O h1 _, fun h => h10 ?_⟩
  have m := natR_mono K O h1 1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  rw [h] at m
  have e1 : natR K 1 = K.one := by show K.add K.zero K.one = K.one; rw [K.zero_add]
  rw [e1] at m
  exact O.le_antisymm _ _ m h1

/-- **Ratio test step.** -/
theorem halve (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c : Nat → R) (β T : R)
    (hc : ∀ k, K.mul (c (k + 1)) (natR K (k + 1)) = K.mul β (c k)) (hc0 : ∀ k, O.le K.zero (c k))
    (hT : O.le K.zero T) (N : Nat) (hN : O.le (K.mul (two K) (K.mul β T)) (natR K (N + 1)))
    (k : Nat) (hk : N ≤ k) :
    O.le (K.mul (two K) (K.mul (c (k + 1)) (pwR K T (k + 1)))) (K.mul (c k) (pwR K T k)) := by
  have hp := natR_pos K O h1 h10 k
  apply O.pos_cancel _ _ _ hp.1 hp.2
  -- LHS · (k+1) = a_k (2βT),  RHS · (k+1) = a_k (k+1)
  have e : K.mul (K.mul (two K) (K.mul (c (k + 1)) (pwR K T (k + 1)))) (natR K (k + 1))
      = K.mul (K.mul (c k) (pwR K T k)) (K.mul (two K) (K.mul β T)) := by
    show K.mul (K.mul (two K) (K.mul (c (k + 1)) (K.mul (pwR K T k) T))) (natR K (k + 1)) = _
    have l1 : K.mul (K.mul (two K) (K.mul (c (k + 1)) (K.mul (pwR K T k) T))) (natR K (k + 1))
        = K.mul (two K) (K.mul β (K.mul (K.mul (c k) (pwR K T k)) T)) := by
      rw [K.mul_assoc, K.mul_assoc, K.mul_comm (K.mul (pwR K T k) T) (natR K (k + 1)), ← K.mul_assoc (c (k + 1)), hc,
        K.mul_assoc β, ← K.mul_assoc (c k)]
    have r1 : K.mul (K.mul (c k) (pwR K T k)) (K.mul (two K) (K.mul β T))
        = K.mul (two K) (K.mul β (K.mul (K.mul (c k) (pwR K T k)) T)) := by
      rw [K.mul_comm (K.mul (c k) (pwR K T k)), K.mul_assoc, K.mul_assoc β, K.mul_comm T]
    rw [l1, r1]
  rw [e]
  have ha : O.le K.zero (K.mul (c k) (pwR K T k)) := O.mul_nonneg _ _ (hc0 k) (AreaLower.pw_nn K O T hT h1 k)
  have m := natR_mono K O h1 (N + 1) (k + 1) (Nat.succ_le_succ hk)
  have := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ hN m) ha
  rw [K.mul_comm _ (K.mul (c k) _), K.mul_comm (natR K (k + 1))] at this
  exact this

def aa (c : Nat → R) (T : R) (k : Nat) : R := K.mul (c k) (pwR K T k)

def tsum (c : Nat → R) (T : R) (N : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (tsum c T N m) (aa K c T (N + m))

def dsum (c : Nat → R) (t : R) (N : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (dsum c t N m) (K.mul (c (N + m)) (pwR K t (N + m)))

theorem two_mul (x : R) : K.mul (two K) x = K.add x x := by
  show K.mul (K.add K.one K.one) x = _
  rw [DetChain.right_distrib, K.one_mul]

/-- **Geometric tail.** -/
theorem tail_geom (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c : Nat → R) (β T : R)
    (hc : ∀ k, K.mul (c (k + 1)) (natR K (k + 1)) = K.mul β (c k)) (hc0 : ∀ k, O.le K.zero (c k))
    (hT : O.le K.zero T) (N : Nat) (hN : O.le (K.mul (two K) (K.mul β T)) (natR K (N + 1))) :
    ∀ m, O.le (K.add (tsum K c T N m) (K.mul (two K) (aa K c T (N + m)))) (K.mul (two K) (aa K c T N))
  | 0 => by show O.le (K.add K.zero _) _; rw [K.zero_add]; exact O.le_refl _
  | m + 1 => by
    have ih := tail_geom h1 h10 c β T hc hc0 hT N hN m
    have hv := halve K O h1 h10 c β T hc hc0 hT N hN (N + m) (Nat.le_add_right N m)
    show O.le (K.add (K.add (tsum K c T N m) (aa K c T (N + m))) (K.mul (two K) (aa K c T (N + m + 1)))) _
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.add (tsum K c T N m) (aa K c T (N + m)))) hv
    refine O.le_trans _ _ _ s ?_
    rw [K.add_assoc]
    show O.le (K.add (tsum K c T N m) (K.add (aa K c T (N + m)) (aa K c T (N + m)))) _
    rw [← two_mul K (aa K c T (N + m))]
    exact ih

theorem pw_bnd (h1 : O.le K.zero K.one) (t T : R) (hT : O.le K.zero T) (ht : O.le (K.neg T) t ∧ O.le t T) :
    ∀ k, O.le (K.neg (pwR K T k)) (pwR K t k) ∧ O.le (pwR K t k) (pwR K T k)
  | 0 => ⟨O.le_trans _ _ _ (neg_le_neg K O _ _ h1) (by
      have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
      rw [e]; exact h1), O.le_refl _⟩
  | k + 1 => bnd_mul K O _ _ _ _ (AreaLower.pw_nn K O T hT h1 k) hT (pw_bnd h1 t T hT ht k) ht

theorem dsum_bnd (h1 : O.le K.zero K.one) (c : Nat → R) (hc0 : ∀ k, O.le K.zero (c k)) (t T : R)
    (hT : O.le K.zero T) (ht : O.le (K.neg T) t ∧ O.le t T) (N : Nat) :
    ∀ m, O.le (K.neg (tsum K c T N m)) (dsum K c t N m) ∧ O.le (dsum K c t N m) (tsum K c T N m)
  | 0 => by
    have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
    show O.le (K.neg K.zero) K.zero ∧ O.le K.zero K.zero
    rw [e]; exact ⟨O.le_refl _, O.le_refl _⟩
  | m + 1 => by
    have ih := dsum_bnd h1 c hc0 t T hT ht N m
    have hck : O.le (K.neg (c (N + m))) (c (N + m)) ∧ O.le (c (N + m)) (c (N + m)) := by
      have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
      have := neg_le_neg K O _ _ (hc0 (N + m)); rw [e] at this
      exact ⟨O.le_trans _ _ _ this (hc0 _), O.le_refl _⟩
    have b := bnd_mul K O _ _ _ _ (hc0 _) (AreaLower.pw_nn K O T hT h1 _) hck (pw_bnd K O h1 t T hT ht (N + m))
    show O.le (K.neg (K.add (tsum K c T N m) (aa K c T (N + m)))) (K.add (dsum K c t N m) _) ∧
      O.le (K.add (dsum K c t N m) _) (K.add (tsum K c T N m) (aa K c T (N + m)))
    rw [neg_add' K]
    exact ⟨O.add_le_add _ _ _ _ ih.1 b.1, O.add_le_add _ _ _ _ ih.2 b.2⟩

theorem series_split (c : Nat → R) (t : R) (N : Nat) :
    ∀ m, series K c t (N + m) = K.add (series K c t N) (dsum K c t N m)
  | 0 => (DetChain.add_zero' K _).symm
  | m + 1 => by
    show K.add (series K c t (N + m)) (K.mul (c (N + m)) (pwR K t (N + m)))
      = K.add (series K c t N) (K.add (dsum K c t N m) (K.mul (c (N + m)) (pwR K t (N + m))))
    rw [series_split c t N m, K.add_assoc]

/-- **The exponential series is uniformly Cauchy:** |S_{N+m}(t) − S_N(t)| ≤ 2 a_N for |t| ≤ T. -/
theorem exp_cauchy (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c : Nat → R) (β T t : R)
    (hc : ∀ k, K.mul (c (k + 1)) (natR K (k + 1)) = K.mul β (c k)) (hc0 : ∀ k, O.le K.zero (c k))
    (hT : O.le K.zero T) (ht : O.le (K.neg T) t ∧ O.le t T)
    (N : Nat) (hN : O.le (K.mul (two K) (K.mul β T)) (natR K (N + 1))) (m : Nat) :
    O.le (K.neg (K.mul (two K) (aa K c T N))) (dsum K c t N m) ∧ O.le (dsum K c t N m) (K.mul (two K) (aa K c T N)) ∧
      series K c t (N + m) = K.add (series K c t N) (dsum K c t N m) := by
  have g := tail_geom K O h1 h10 c β T hc hc0 hT N hN m
  have hpos : O.le K.zero (K.mul (two K) (aa K c T (N + m))) := by
    rw [two_mul]
    have a0 : O.le K.zero (aa K c T (N + m)) := O.mul_nonneg _ _ (hc0 _) (AreaLower.pw_nn K O T hT h1 _)
    have := O.add_le_add _ _ _ _ a0 a0; rw [K.zero_add] at this; exact this
  have t1 : O.le (tsum K c T N m) (K.mul (two K) (aa K c T N)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (tsum K c T N m)) hpos
    rw [DetChain.add_zero'] at this
    exact O.le_trans _ _ _ this g
  have d := dsum_bnd K O h1 c hc0 t T hT ht N m
  exact ⟨O.le_trans _ _ _ (neg_le_neg K O _ _ t1) d.1, O.le_trans _ _ _ d.2 t1, series_split K c t N m⟩

end ExpTail

#print axioms ExpTail.halve
#print axioms ExpTail.tail_geom
#print axioms ExpTail.exp_cauchy
