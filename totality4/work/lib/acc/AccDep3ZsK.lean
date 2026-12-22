import lib.acc.AccDep3Zs
/-
  lib/acc/AccDep3ZsK.lean — T46 shared library, P vs NP cell 5' (round 403, wall W60/depth 3: the number of merged
  zero-sum blocks). With K0 = n div L windows (L = 10(s+1)), the block sizes lie in 1..L; the most frequent size w
  (sum_byval, big_size, pigeonhole over L+1 values) is positive, and if c w = 1 mod q with c ≤ C (hinv: an inverse
  table for 1..L, e.g. q prime > L), the K merged blocks satisfy n div L ≤ (L+1)(K+1)C (cnt_grp). dep3_zs_n: a
  depth-3 MOD_6 circuit (any output map) computing MOD_q with s bad bottom gates has such a K with
  2KJ ≤ 8(12+2Q) W_m + K whenever 8(12+2Q) 2^J ≤ K.
    sum_byval, cnt_zero_of, big_size, cnt_grp, dep3_zs_n
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3ZsK
open LibMod (md dv)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashSum (gsum_add gsum_pt)
open LibAccHashAvg (cX)
open LibAccBlockSub (colsum)
open LibAccBlockMake (grp cnt_split grp_inv)
open LibAccPigeonCol (amx amx_lt sum_le_max)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccZsBlk (zs_card gsum_zero')
open LibAccDep3Zs (bwZ Ew KZ dep3_zs)

theorem sum_byval (f : Nat → Nat) (N : Nat) : ∀ K, (∀ k, k < K → f k < N) →
    gsum (fun w => cntS (fun k => Nat.beq (f k) w) K) N = K
  | 0, _ => gsum_zero' _ N (fun _ _ => rfl)
  | K + 1, hf => by
    show gsum (fun w => cntS (fun k => Nat.beq (f k) w) K + cond (Nat.beq (f K) w) 1 0) N = K + 1
    rw [gsum_add, sum_byval f N K (fun k hk => hf k (Nat.lt_succ_of_lt hk))]
    exact congrArg (K + ·) (gsum_pt (fun _ => 1) (f K) N (hf K (Nat.lt_succ_self K)))

theorem cnt_zero_of (P : Nat → Bool) : ∀ K, (∀ k, k < K → P k = false) → cntS P K = 0
  | 0, _ => rfl
  | K + 1, h => by
    show cntS P K + cond (P K) 1 0 = 0
    rw [cnt_zero_of P K (fun k hk => h k (Nat.lt_succ_of_lt hk)), h K (Nat.lt_succ_self K)]
    rfl

/-- **The most frequent value class.** -/
theorem big_size (f : Nat → Nat) (L K : Nat) (hf : ∀ k, k < K → f k < L + 1) :
    K ≤ (L + 1) * cntS (fun k => Nat.beq (f k) (amx (fun w => cntS (fun k => Nat.beq (f k) w) K) (L + 1))) K := by
  have e := sum_byval f (L + 1) K hf
  have m := sum_le_max (fun w => cntS (fun k => Nat.beq (f k) w) K) (L + 1)
  rw [e] at m
  exact m

theorem cnt_grp (E : Nat → Bool) (c K : Nat) (hc : 0 < c) : cntS E K ≤ ((grp E c K).1 + 1) * c := by
  rw [cnt_split E c hc K, Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.le_of_lt (grp_inv E c 0 hc K).2) _

/-- **Depth-3 bound in n with zero-sum blocks.** -/
theorem dep3_zs_n (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r C : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hn0 : 0 < n)
    (hinv : ∀ w, 0 < w → w ≤ 10 * (cntS Bd R + 1) → ∃ c, 0 < c ∧ c ≤ C ∧ md (Q + 1) (c * w) = md (Q + 1) 1)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K, dv (10 * (cntS Bd R + 1)) n ≤ (10 * (cntS Bd R + 1) + 1) * ((K + 1) * C) ∧
      ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
        2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  have hpos : ∀ J, 0 < 8 * (12 + 2 * Q) * 2 ^ J := fun J => Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.lt_of_lt_of_le (by decide : 0 < 12) (Nat.le_add_right 12 _))) (LibAccScaleSum.pow2_pos J)
  have hn : 10 * (cntS Bd R + 1) * dv (10 * (cntS Bd R + 1)) n ≤ n := by
    have e := LibMod.spec (10 * (cntS Bd R + 1)) n
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e.symm)
  cases hK0 : dv (10 * (cntS Bd R + 1)) n with
  | zero => exact ⟨0, Nat.zero_le _, fun J hJ => absurd hJ (Nat.not_le_of_gt (hpos J))⟩
  | succ K1 =>
    rw [hK0] at hn
    let f : Nat → Nat := fun k => colsum (fun _ => 1) (bwZ Bd R ab (K1 + 1)) n k
    have hf : ∀ k, k < K1 + 1 → f k < 10 * (cntS Bd R + 1) + 1 :=
      fun k hk => Nat.lt_succ_of_le (zs_card _ _ _ _ k hk hn).2
    let w := amx (fun w => cntS (fun k => Nat.beq (f k) w) (K1 + 1)) (10 * (cntS Bd R + 1) + 1)
    have hbig := big_size f (10 * (cntS Bd R + 1)) (K1 + 1) hf
    have wpos : 0 < w := by
      cases hw : w with
      | succ _ => exact Nat.succ_pos _
      | zero =>
        have z : cntS (fun k => Nat.beq (f k) w) (K1 + 1) = 0 := cnt_zero_of _ _ (fun k hk => by
          show Nat.beq (f k) w = false
          rw [hw]
          exact LibAccMod2Affine.beq_ne (Nat.ne_of_gt (zs_card _ _ _ _ k hk hn).1))
        have hbig' : K1 + 1 ≤ (10 * (cntS Bd R + 1) + 1) * cntS (fun k => Nat.beq (f k) w) (K1 + 1) := hbig
        rw [z, Nat.mul_zero] at hbig'
        exact absurd hbig' (Nat.not_succ_le_zero K1)
    have wle : w ≤ 10 * (cntS Bd R + 1) :=
      Nat.le_of_lt_succ (amx_lt _ _ (Nat.succ_pos _))
    match hinv w wpos wle with
    | ⟨c, hc0, hcC, hcw⟩ =>
      refine ⟨KZ Bd R ab (K1 + 1) n w c, ?_, fun J hJ =>
        dep3_zs Q h6 n R r (K1 + 1) w c ab hb wm hm T Bd hn0 hn hc0 hcw hgood hc J hJ⟩
      have g := cnt_grp (Ew Bd R ab (K1 + 1) n w) c (K1 + 1) hc0
      have g' : cntS (fun k => Nat.beq (f k) w) (K1 + 1) ≤ (KZ Bd R ab (K1 + 1) n w c + 1) * C :=
        Nat.le_trans g (Nat.mul_le_mul_left _ hcC)
      exact Nat.le_trans hbig (Nat.mul_le_mul_left _ g')

end LibAccDep3ZsK

#print axioms LibAccDep3ZsK.sum_byval
#print axioms LibAccDep3ZsK.cnt_zero_of
#print axioms LibAccDep3ZsK.big_size
#print axioms LibAccDep3ZsK.cnt_grp
#print axioms LibAccDep3ZsK.dep3_zs_n
