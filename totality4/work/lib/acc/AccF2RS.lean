/-
  lib/acc/AccF2RS.lean — T46 shared library, P vs NP cell 5' (round 1629, piece (d1) of mod3_lower2):
  **Razborov–Smolensky modulo 2 over F_4** for AF formulas whose MOD gates have modulus 2, the characteristic-2
  companion of AccFpRS.rs_fp. For every such formula f with OR/AND fan-in <= K and every t >= 1 there is a seed tuple
  tau of length t such that the approximation apAp 2 tau f, read in {0,1} inside F_4, has F_4-degree <= t^(depth f)
  (dg2_pow with AccF2Gates.deg_app2) and 2^t * errCntp 2 ell f tau <= 2^ell * szA f (rs_f2). The error count is the
  P-generic AccFpCnt.bad_cntp at P = 2; the seed is found by "some element is at most the average".
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpRS
import lib.acc.AccF2Gates

namespace LibAccF2RS
open Found.Pnp815 LibAccF3Deg LibAccF3RS LibAccEwAF2 LibAccEwAF3 LibAccEwAF4 LibAccEwAF5 LibAccSmallBias LibAccUnionL
  LibAccRSCount LibAccEwMulti LibAccEwSplit LibAccFpDeg LibAccFpAp LibAccFpCnt LibAccFpRS LibAccF2Deg LibAccF2Gates

mutual
/-- **dg2 t f <= t^depth.** -/
theorem dg2_pow (t : Nat) (ht : 1 ≤ t) : ∀ f : AF, dg2 t f ≤ t ^ dpA f
  | .var _ => Nat.le_refl 1
  | .neg f => dg2_pow t ht f
  | .andG l => by
    show dgL2 t l * t ≤ t ^ (dpL l) * t
    exact Nat.mul_le_mul_right _ (dgL2_pow t ht l)
  | .orG l => by
    show dgL2 t l * t ≤ t ^ (dpL l) * t
    exact Nat.mul_le_mul_right _ (dgL2_pow t ht l)
  | .modG _ l => by
    show dgL2 t l ≤ t ^ (dpL l) * t
    exact Nat.le_trans (dgL2_pow t ht l) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ ht))
theorem dgL2_pow (t : Nat) (ht : 1 ≤ t) : ∀ l : AFL, dgL2 t l ≤ t ^ dpL l
  | .nil => Nat.zero_le _
  | .cons f l =>
    max_le _ _ _
      (Nat.le_trans (dg2_pow t ht f) (LibAccEwParam.pow_le_exp ht (max_l _ _)))
      (Nat.le_trans (dgL2_pow t ht l) (LibAccEwParam.pow_le_exp ht (max_r _ _)))
end

/-- **Razborov–Smolensky modulo 2.** -/
theorem rs_f2 (ell K t : Nat) (ht : 1 ≤ t) (f : AF) (hm : ModPp 2 f) (hK : FanK K f) :
    ∃ τ : List (List Nat), τ.length = t ∧
      Deg2 ell (t ^ dpA f) (fun y => LibAccF4.bf (apAp 2 τ f y)) ∧
      2 ^ t * errCntp 2 ell f τ ≤ 2 ^ ell * szA f := by
  have hP : 0 < 2 := Nat.succ_pos 1
  have hsum : sumS (fun τ => 2 ^ t * errCntp 2 ell f τ) (LibAccListed.tupL 2 K t) ≤
      (LibAccListed.tupL 2 K t).length * (2 ^ ell * szA f) := by
    have s1 : sumS (fun τ => errCntp 2 ell f τ) (LibAccListed.tupL 2 K t) ≤
        sumS (fun y => sumS (fun τ => ib (badAp 2 τ y f)) (LibAccListed.tupL 2 K t)) (cube ell) := by
      rw [LibAccEwProb.swap_sum (fun y τ => ib (badAp 2 τ y f))]
      exact sumS_le (fun τ => sumS_le (fun y => err_le_badp 2 hP f hm τ y) _) _
    have s2 : sumS (fun y => sumS (fun τ => ib (badAp 2 τ y f)) (LibAccListed.tupL 2 K t) * 2 ^ t) (cube ell) ≤
        sumS (fun _ => gcA f * 2 ^ (K * t)) (cube ell) :=
      sumS_le (fun y => by rw [Nat.mul_comm]; exact bad_cntp 2 hP K t y f hK) _
    rw [LibAccFqRounds.sumS_mul, sumS_const, len_sum, LibAccEwAvg.len_cube] at s2
    have s3 : sumS (fun τ => 2 ^ t * errCntp 2 ell f τ) (LibAccListed.tupL 2 K t) =
        sumS (fun τ => errCntp 2 ell f τ) (LibAccListed.tupL 2 K t) * 2 ^ t := by
      rw [← LibAccFqRounds.sumS_mul]; exact LibAccFqRounds.sumS_congr (fun τ => Nat.mul_comm _ _) _
    rw [s3, LibAccConvClosed.len_tupL, pow_mul']
    refine Nat.le_trans (Nat.mul_le_mul_right _ s1) (Nat.le_trans s2 ?_)
    have hg := gc_le_sz f
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2 ^ ell) hg))
    generalize gcA f = G; generalize 2 ^ (K * t) = N; generalize 2 ^ ell = Q; lib_nat
  have hpos : 0 < (LibAccListed.tupL 2 K t).length := by
    rw [LibAccConvClosed.len_tupL]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one
      (LibAccEwParam.one_le_pow _ (LibAccEwParam.one_le_pow 2 (Nat.le_add_left 1 1) K) t)
  have ⟨τ, hτt, hτ⟩ := ex_le_avg _ _ _ _ (allq_tupP 2 K t) hpos hsum
  exact ⟨τ, hτt, deg2_le (deg_app2 ell t τ hτt f) (dg2_pow t ht f), hτ⟩

end LibAccF2RS

#print axioms LibAccF2RS.dg2_pow
#print axioms LibAccF2RS.dgL2_pow
#print axioms LibAccF2RS.rs_f2
