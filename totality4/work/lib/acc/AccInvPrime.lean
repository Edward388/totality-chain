import lib.acc.AccDep3ZsK
import lib.ASigPrimeExp
/-
  lib/acc/AccInvPrime.lean — T46 shared library, P vs NP cell 5' (round 404, wall W60/depth 3: the inverse table).
  For a prime q = Q'+2 and 0 < w < q, c = (w^Q' mod q) is an inverse of w mod q with 0 < c ≤ q (inv_prime, from
  Fermat LibASigPrimeExp.fermat_md, no choice). dep3_zs_prime: the zero-sum depth-3 bound of AccDep3ZsK for MOD_q
  with q prime and q > L = 10(s+1): a depth-3 MOD_6 circuit (any output map) computing MOD_q with s bad bottom gates
  has K merged blocks with n div L ≤ (L+1)(K+1) q and 2KJ ≤ 8(12+2(q-1)) W_m + K whenever 8(12+2(q-1)) 2^J ≤ K.
    inv_prime, dep3_zs_prime
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccInvPrime
open LibMod (md dv)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)

/-- **Inverse mod a prime, from Fermat.** -/
theorem inv_prime (Q' : Nat) (hp : LibZp.Prime1 (Q' + 1)) (w : Nat) (hw0 : 0 < w) (hwq : w < Q' + 2) :
    ∃ c, 0 < c ∧ c ≤ Q' + 2 ∧ md (Q' + 2) (c * w) = md (Q' + 2) 1 := by
  have qpos : 0 < Q' + 2 := Nat.succ_pos _
  have ha : md (Q' + 2) w ≠ 0 := by
    rw [LibMod.md_of_lt qpos hwq]; exact Nat.ne_of_gt hw0
  have f := LibASigPrimeExp.fermat_md (k := Q' + 1) (Nat.succ_le_succ (Nat.zero_le Q')) hp ha
  have one : md (Q' + 2) 1 = 1 := LibMod.md_of_lt qpos (Nat.succ_lt_succ (Nat.succ_pos Q'))
  have key : md (Q' + 2) (md (Q' + 2) (w ^ Q') * w) = md (Q' + 2) 1 := by
    rw [LibMod.md_mul_l qpos, one]
    exact f
  refine ⟨md (Q' + 2) (w ^ Q'), ?_, Nat.le_of_lt (LibMod.md_lt qpos _), key⟩
  cases hc : md (Q' + 2) (w ^ Q') with
  | succ _ => exact Nat.succ_pos _
  | zero =>
    rw [hc, Nat.zero_mul, one] at key
    exact absurd key (by
      show md (Q' + 2) 0 ≠ 1
      rw [LibMod.md_of_lt qpos qpos]; exact Nat.zero_ne_one)

/-- **Depth-3 zero-sum bound for MOD_q, q prime > 10(s+1).** -/
theorem dep3_zs_prime (Q' : Nat) (hp : LibZp.Prime1 (Q' + 1)) (n R r : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hn0 : 0 < n) (hL : 10 * (cntS Bd R + 1) < Q' + 2)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q' + 2) (sw (fun _ => 1) x n)) 0) :
    ∃ K, dv (10 * (cntS Bd R + 1)) n ≤ (10 * (cntS Bd R + 1) + 1) * ((K + 1) * (Q' + 2)) ∧
      ∀ J, 8 * (12 + 2 * (Q' + 1)) * 2 ^ J ≤ K →
        2 * K * J ≤ 8 * (12 + 2 * (Q' + 1)) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  have h6 : md (Q' + 2) 6 ≠ 0 := by
    have l6 : 6 < Q' + 2 := Nat.lt_of_lt_of_le (by decide : 6 < 10)
      (Nat.le_trans (Nat.le_mul_of_pos_right 10 (Nat.succ_pos _)) (Nat.le_of_lt hL))
    rw [LibMod.md_of_lt (Nat.succ_pos _) l6]; decide
  exact LibAccDep3ZsK.dep3_zs_n (Q' + 1) h6 n R r (Q' + 2) ab hb wm hm T Bd hn0
    (fun w hw0 hwL => inv_prime Q' hp w hw0 (Nat.lt_of_le_of_lt hwL hL)) hgood hc

end LibAccInvPrime

#print axioms LibAccInvPrime.inv_prime
#print axioms LibAccInvPrime.dep3_zs_prime
