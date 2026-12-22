/-
  lib/acc/AccW4Cover.lean — T46 shared library, P vs NP cell 5' (round 52a, wall W4 for overlapping blocks): the
  Nechiporuk ceiling for a cover. Blocks B i (i < k) may overlap, each variable below n lying in at most ρ of them.
  For any F reading only the variables below n and pairwise-separated families Zs i, there are exponents e i with
  |Zs i| ≤ 2^(e i) and
      L · Σ_{i<k} e i ≤ n·(ρ·n) + L·k        whenever 2^L ≤ n                       (w4_cover)
  So a cover of multiplicity ρ raises the ceiling by at most the factor ρ, and every formula leaf below a gate is
  charged in up to ρ blocks as well (the formula side of nech_of grows by the same factor): the bound on leaves stays
  at about n²/log n.
    sI_le_c     Σ_{p<n} f p ≤ c·n when f p ≤ c below n
    cover_sum   Σ_i |B i ∩ [0, n)| ≤ ρ·n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW4Sum

namespace LibAccW4Cover
open LibAccNechCeil LibAccNechED LibAccW5Sum LibAccW4Sum

theorem sI_le_c (f : Nat → Nat) (c : Nat) : ∀ n, (∀ p, p < n → f p ≤ c) → sI f n ≤ c * n
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    show sI f n + f n ≤ c * (n + 1)
    rw [Nat.left_distrib, Nat.mul_one]
    exact Nat.add_le_add (sI_le_c f c n (fun p hp => h p (Nat.lt_succ_of_lt hp))) (h n (Nat.lt_succ_self n))

/-- **The overlapping blocks share the n variables ρ times.** -/
theorem cover_sum (B : Nat → Nat → Bool) (k n ρ : Nat) (hρ : ∀ p, p < n → sI (fun i => ind (B i p)) k ≤ ρ) :
    sI (fun i => cntIn (B i) n) k ≤ ρ * n := by
  rw [sI_congr _ _ (fun i => cntIn_sI (B i) n) k, dswap (fun i p => ind (B i p)) k n]
  exact sI_le_c _ ρ n hρ

/-- **W4 for a cover of multiplicity ρ.** -/
theorem w4_cover (B : Nat → Nat → Bool) (k n ρ L : Nat) (hL : 2 ^ L ≤ n)
    (hρ : ∀ p, p < n → sI (fun i => ind (B i p)) k ≤ ρ) (F : (Nat → Bool) → Bool)
    (hF : ∀ x x', (∀ p, p < n → x p = x' p) → F x = F x') (Zs : Nat → List (Nat → Bool))
    (hp : ∀ i, i < k → LibAccNechSep.PW (Sub (B i) F) (Zs i)) :
    ∃ e : Nat → Nat, (∀ i, i < k → (Zs i).length ≤ 2 ^ e i) ∧ L * sI e k ≤ n * (ρ * n) + L * k := by
  refine ⟨fun i => eB (B i) n L, fun i hi => ?_, ?_⟩
  · have hc := nech_ceiling (B i) F n hF (Zs i) (hp i hi)
    show (Zs i).length ≤ 2 ^ eB (B i) n L
    unfold eB
    cases h : Nat.blt (cntIn (B i) n) L with
    | true => exact hc.2
    | false => exact hc.1
  · rw [← sI_mul]
    refine Nat.le_trans (sI_mono _ _ (fun i => blk_meas (B i) n L hL) k) ?_
    rw [sI_add, sI_mul, sI_const]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n (cover_sum B k n ρ hρ)) _

end LibAccW4Cover

#print axioms LibAccW4Cover.sI_le_c
#print axioms LibAccW4Cover.cover_sum
#print axioms LibAccW4Cover.w4_cover
