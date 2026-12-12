/-
  ym/WeightBound — T45, cycle 101 (Lad5 input "SU(2) weight bounds"): the Wilson plaquette weight is 1 + f, |f| ≤ 2β.

  For t = Re tr U/2 ∈ [−1, 1] and the exponential coefficients c_k = β^k/k! (c₀ = 1, c_{k+1}(k+1) = β c_k):
    weight_bound    for 0 ≤ β ≤ 1 and every truncation N ≥ 1:  S_N(t) = 1 + f with −2β ≤ f ≤ 2β
    weight_le_one   for s = t − 1 ≤ 0, −1 ≤ βs, 2β(−s) ≤ 3: every truncation S_{2+m}(s) of e^{βs} is ≤ 1
  so the normalised weight e^{β(t−1)} = c₀ + f with c₀ = 1, −4β ≤ f ≤ 0, m = 1 − 4β (the exact hypotheses of AreaG/GapG).
  So the fluctuation of the plaquette weight is O(β) uniformly in the link variables: the smallness hypothesis
  ε = 2β → 0 of the strong-coupling theorems (AreaG, GapG/GapZd, Lad5) holds for the Wilson action at small β, with
  m = 1 − 2β. (Limit N → ∞ by completeness of ℝ.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ExpTail

namespace WeightBound

open YMChain LinkIntegral Signed Geom WilsonGram Indep ExpTail

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Weight bound.** -/
theorem weight_bound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c : Nat → R) (β t : R)
    (hc : ∀ k, K.mul (c (k + 1)) (natR K (k + 1)) = K.mul β (c k)) (hc0 : ∀ k, O.le K.zero (c k))
    (hc00 : c 0 = K.one) (hβ : O.le K.zero β) (hβ1 : O.le β K.one) (ht : O.le (K.neg K.one) t ∧ O.le t K.one)
    (m : Nat) :
    series K c t (1 + m) = K.add K.one (dsum K c t 1 m) ∧
      O.le (K.neg (K.mul (two K) β)) (dsum K c t 1 m) ∧ O.le (dsum K c t 1 m) (K.mul (two K) β) := by
  have hN : O.le (K.mul (two K) (K.mul β K.one)) (natR K (1 + 1)) := by
    have e2 : natR K (1 + 1) = K.mul (two K) K.one := by
      show K.add (K.add K.zero K.one) K.one = K.mul (K.add K.one K.one) K.one
      rw [K.zero_add, K.mul_comm, K.one_mul]
    rw [e2, K.mul_comm β K.one, K.one_mul]
    have two0 : O.le K.zero (two K) := by
      have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this
    rw [K.mul_comm (two K) β, K.mul_comm (two K) K.one]
    exact O.mul_le_mul_right _ _ _ hβ1 two0
  have ec := exp_cauchy K O h1 h10 c β K.one t hc hc0 h1 ht 1 hN m
  have c1 : c 1 = β := by
    have := hc 0
    rw [hc00, K.mul_comm β K.one, K.one_mul] at this
    have e1 : natR K (0 + 1) = K.one := by show K.add K.zero K.one = K.one; rw [K.zero_add]
    rw [e1, K.mul_comm, K.one_mul] at this
    exact this
  have ea : aa K c K.one 1 = β := by
    show K.mul (c 1) (K.mul K.one K.one) = β
    rw [K.one_mul, K.mul_comm, K.one_mul, c1]
  have es : series K c t 1 = K.one := by
    show K.add K.zero (K.mul (c 0) K.one) = K.one
    rw [K.zero_add, hc00, K.one_mul]
  rw [ea] at ec
  refine ⟨?_, ec.1, ec.2.1⟩
  rw [ec.2.2, es]

/-- **The normalised Wilson weight is at most 1:** for s ≤ 0 (s = t − 1, t = Re tr U/2), −1 ≤ βs and 2β(−s) ≤ 3, every
  truncation S_{2+m}(s) of e^{βs} is ≤ 1. With weight_bound (T = −s ≤ 2): 1 − 4β ≤ S ≤ 1, i.e. c₀ = 1, f ∈ [−4β, 0]. -/
theorem weight_le_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c : Nat → R) (β s : R)
    (hc : ∀ k, K.mul (c (k + 1)) (natR K (k + 1)) = K.mul β (c k)) (hc0 : ∀ k, O.le K.zero (c k))
    (hc00 : c 0 = K.one) (hβ : O.le K.zero β) (hs : O.le s K.zero) (hbs : O.le (K.neg K.one) (K.mul β s))
    (hN : O.le (K.mul (two K) (K.mul β (K.neg s))) (natR K (2 + 1))) (m : Nat) :
    O.le (series K c s (2 + m)) K.one := by
  have hT : O.le K.zero (K.neg s) := le_neg_of K O s hs
  have ht : O.le (K.neg (K.neg s)) s ∧ O.le s (K.neg s) := by
    rw [neg_neg' K]; exact ⟨O.le_refl _, O.le_trans _ _ _ hs hT⟩
  have ec := exp_cauchy K O h1 h10 c β (K.neg s) s hc hc0 hT ht 2 hN m
  have c1 : c 1 = β := by
    have := hc 0
    rw [hc00, K.mul_comm β K.one, K.one_mul] at this
    have e1 : natR K (0 + 1) = K.one := by show K.add K.zero K.one = K.one; rw [K.zero_add]
    rw [e1, K.mul_comm, K.one_mul] at this
    exact this
  have c2 : K.mul (two K) (c 2) = K.mul β β := by
    have := hc 1
    have e2 : natR K (1 + 1) = two K := by show K.add (K.add K.zero K.one) K.one = _; rw [K.zero_add]; rfl
    rw [e2, c1, K.mul_comm] at this
    exact this
  have es : series K c s 2 = K.add K.one (K.mul β s) := by
    show K.add (K.add K.zero (K.mul (c 0) K.one)) (K.mul (c 1) (K.mul K.one s)) = _
    rw [K.zero_add, hc00, K.one_mul, K.one_mul, c1]
  have ea : K.mul (two K) (aa K c (K.neg s) 2) = K.mul (K.mul β s) (K.mul β s) := by
    show K.mul (two K) (K.mul (c 2) (K.mul (K.mul K.one (K.neg s)) (K.neg s))) = _
    rw [K.one_mul, CenterExp.neg_mul_neg, ← K.mul_assoc, c2, K.mul_assoc, ← K.mul_assoc β s s,
      K.mul_comm (K.mul β s) s, ← K.mul_assoc, K.mul_assoc]
  rw [ec.2.2, es]
  have up := ec.2.1
  rw [ea] at up
  -- 1 + x + d ≤ 1 + x + x² = 1 + x(1 + x) ≤ 1
  let x := K.mul β s
  have hx : O.le x K.zero := by
    have := O.mul_le_mul_right _ _ _ hs hβ
    rw [K.mul_comm, DetChain.zero_mul'] at this; exact this
  have h1x : O.le K.zero (K.add K.one x) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) hbs
    rw [K.add_neg] at this; exact this
  have key : O.le (K.add x (K.mul x x)) K.zero := by
    have p := O.mul_nonneg _ _ (le_neg_of K O x hx) h1x
    rw [neg_mul' K, K.distrib, K.mul_comm x K.one, K.one_mul] at p
    have := neg_le_neg K O _ _ p
    rw [neg_neg' K] at this
    have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
    rw [e] at this; exact this
  have s1 := O.add_le_add _ _ _ _ (O.le_refl (K.add K.one x)) up
  refine O.le_trans _ _ _ s1 ?_
  rw [K.add_assoc]
  have := O.add_le_add _ _ _ _ (O.le_refl K.one) key
  rw [DetChain.add_zero'] at this
  exact this

end WeightBound

#print axioms WeightBound.weight_bound
#print axioms WeightBound.weight_le_one
