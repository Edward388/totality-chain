/-
  ym/Bridge2D — T45, cycle 5 (B, two dimensions): the bridge with an explicit number of steps.

  In two dimensions decimation of 2 × 2 plaquettes is exact: a ↦ a⁴ on every character coefficient
  (BridgeChain.iter4, Decimation.dec_contract: a_k ≤ a^(k+1)). With a = r/(r + d) (r, d ∈ ℕ, d ≥ 1),
  the coefficient falls below any threshold B/A after an explicit number of steps:
    bernoulli      (r + d)^(n+1) ≥ r^(n+1) + (n+1) d r^n
    steps_bound    for d ≥ 1, B ≥ 1 and n + 1 = r A:   r^(n+1) · A ≤ (r + d)^(n+1) · B
  i.e. a^(n+1) ≤ B/A. So from every coupling the two-dimensional flow enters the strong-coupling
  range (BridgeLogic) within r·A steps: (H_dec) holds in d = 2. The strong-coupling decay used by
  BridgeLogic (polymer bound S2, cited in YM_MAP) remains a hypothesis there.

  Lean 4 core only, proofs by hand, no axioms.
-/
import FTAChain

namespace Bridge2D

open FTAChain

theorem pow_succ' (x n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

/-- **Bernoulli in ℕ.** -/
theorem bernoulli (r d : Nat) : ∀ n, r ^ (n + 1) + (n + 1) * d * r ^ n ≤ (r + d) ^ (n + 1)
  | 0 => by
    show 1 * r + 1 * d * 1 ≤ 1 * (r + d)
    rw [nmul_one, nmul_comm 1 r, nmul_comm 1 d, nmul_comm 1 (r + d), nmul_one, nmul_one, nmul_one]
    exact Nat.le_refl _
  | n + 1 => by
    have ih := bernoulli r d n
    have step := Nat.mul_le_mul_right (r + d) ih
    rw [← pow_succ' (r + d) (n + 1)] at step
    refine Nat.le_trans ?_ step
    -- X = r^(n+1), Y = (n+1) d r^n
    have e2 : (n + 1) * d * r ^ n * r = (n + 1) * d * r ^ (n + 1) := by
      rw [nmul_assoc ((n + 1) * d), ← pow_succ']
    have hR : (r ^ (n + 1) + (n + 1) * d * r ^ n) * (r + d)
        = (r ^ (n + 1 + 1) + ((n + 1) * d * r ^ (n + 1) + d * r ^ (n + 1))) + (n + 1) * d * r ^ n * d := by
      rw [nright_distrib, nleft_distrib, nleft_distrib, e2, nmul_comm (r ^ (n + 1)) d]
      show r ^ (n + 1 + 1) + d * r ^ (n + 1) + ((n + 1) * d * r ^ (n + 1) + (n + 1) * d * r ^ n * d) = _
      rw [nadd_assoc, ← nadd_assoc (d * r ^ (n + 1)), nadd_comm (d * r ^ (n + 1)) ((n + 1) * d * r ^ (n + 1)),
        ← nadd_assoc]
    have hL : (n + 1 + 1) * d * r ^ (n + 1) = (n + 1) * d * r ^ (n + 1) + d * r ^ (n + 1) := by
      rw [nsucc_mul (n + 1), nright_distrib]
    rw [hR, hL, ← nadd_assoc]
    exact Nat.le_add_right _ _

/-- **The number of steps.** With `n + 1 = r A`, `d ≥ 1`, `B ≥ 1`: `r^(n+1) A ≤ (r+d)^(n+1) B`. -/
theorem steps_bound (r d A B n : Nat) (hd : 1 ≤ d) (hB : 1 ≤ B) (hn : n + 1 = r * A) :
    r ^ (n + 1) * A ≤ (r + d) ^ (n + 1) * B := by
  -- r^(n+1) A = r^n (r A) = r^n (n+1) ≤ (n+1) d r^n · B ≤ (r+d)^(n+1) B
  have e : r ^ (n + 1) * A = (n + 1) * r ^ n := by
    rw [pow_succ', nmul_assoc, hn, nmul_comm]
  rw [e]
  have h1 : (n + 1) * r ^ n ≤ (n + 1) * d * r ^ n := by
    rw [nmul_assoc, nmul_comm d, ← nmul_assoc]
    have := Nat.mul_le_mul_left ((n + 1) * r ^ n) hd
    rw [nmul_one] at this
    exact this
  have h2 : (n + 1) * d * r ^ n ≤ (r + d) ^ (n + 1) :=
    Nat.le_trans (Nat.le_add_left _ _) (bernoulli r d n)
  have h3 : (r + d) ^ (n + 1) ≤ (r + d) ^ (n + 1) * B := by
    have := Nat.mul_le_mul_left ((r + d) ^ (n + 1)) hB
    rw [nmul_one] at this
    exact this
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

end Bridge2D

#print axioms Bridge2D.pow_succ'
#print axioms Bridge2D.bernoulli
#print axioms Bridge2D.steps_bound
