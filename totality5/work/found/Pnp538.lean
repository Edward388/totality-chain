/-
  T330 piece 538. found/Pnp538 -- #SAT for one level above the bottom formulas faster than
  exhaustive search by any constant factor, with concrete parameters (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3, for the circuits of Pnp384.Lay 1: an OR of
  width-k CNFs or an AND of width-k DNFs).

  For f with Lay 1 b f, leaf terms of width at most k on the variables below n (Pnp469.Ok) and at most
  M leaf DNFs, take c = 32 (M+1) k + 1, L n = floor(n / c), D n = n - L n (Pnp536). For every
  constant C >= 1, with 1 + d = 2^(k+2), once
      c (k+2) (4 C d) <= n
  the counting algorithm Pnp524.cntT returns the number of satisfying assignments and visits at
  most 2^n / C leaves of the branching search (depth1_count; Pnp530 with the conditions of
  Pnp533.Gd from Pnp536.gd_of and the blocks of the last level from Pnp535.dm_spec).
  For deeper circuits the leaf bound of Pnp501.nb grows by the number of stars per level, so the
  conditions c^(t+1) <= n cannot be met for t >= 1 with these parameters.
    * a9, depth1_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp537

namespace Found.Pnp538

open Found.Pnp9 (pow2)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp439 (BL)
open Found.Pnp469 (Ok)
open Found.Pnp478 (cntB)
open Found.Pnp481 (toF)
open Found.Pnp503 (ok_inS)
open Found.Pnp524 (cntT cntT_count)
open Found.Pnp525 (selG_mem)
open Found.Pnp527 (selS sel0 workT)
open Found.Pnp528 (Li)
open Found.Pnp534 (savingsP)
open Found.Pnp535 (dv md dm_spec dv_ge)
open Found.Pnp536 (Dc ld_sum gd_of)
open Found.Pnp537 (li_ge)

theorem a9 (K q r : Nat) : K * q + r = r + q * K := by lib_nat

/-- One level above the bottom formulas: exact and faster than 2^n by the factor C. -/
theorem depth1_count (k : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (n M : Nat) (hl : Lay 1 b f)
    (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M) (C d : Nat) (hC : 1 <= C) (hd : 1 + d = pow2 (k + 2))
    (hn : (32 * (M + 1) * k + 1) * ((k + 2) * (2 * C * 2 ^ 1 * d)) <= n) :
    cntT k (Dc (32 * (M + 1) * k + 1)) (selS k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1)))
        (sel0 k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1))) 0 b f n =
      cntB (fun a => evC a f) ((BL n).map toF) /\
    C * workT k (Dc (32 * (M + 1) * k + 1)) (selS k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1)))
        (sel0 k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1))) 0 b f n <= 2 ^ n := by
  have hc1 : 1 <= 32 * (M + 1) * k + 1 := Nat.le_add_left 1 _
  have hk2 : 1 <= k + 2 := Nat.le_add_left 1 (k + 1)
  refine ⟨cntT_count k _ _ _ _ (ld_sum _ hc1)
      (fun t' b' n' f' => selG_mem k _ _ (t' + 2) b' n' f') (fun b' n' f' => selG_mem k _ _ 1 b' n' f')
      0 b f n hl (ok_inS _ _ f hO), ?_⟩
  have hpow : (32 * (M + 1) * k + 1) ^ (0 + 1) * ((k + 2) * (2 * C * 2 ^ 1 * d)) <= n := by
    show 1 * (32 * (M + 1) * k + 1) * ((k + 2) * (2 * C * 2 ^ 1 * d)) <= n
    rw [Nat.one_mul]
    exact hn
  have hd1 : 1 <= d := by
    have t2 : 1 + 1 <= 1 + d := by
      rw [hd]
      exact Nat.add_le_add (Found.Pnp334.pow2_pos (k + 1)) (Found.Pnp334.pow2_pos (k + 1))
    exact Found.Owf3.add_cancel_le 1 1 d t2
  have hm1 : 1 <= (k + 2) * (2 * C * 2 ^ 1 * d) :=
    Nat.mul_le_mul hk2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ 1) hC) (Nat.le_succ 1)) hd1)
  have hcn : (32 * (M + 1) * k + 1) ^ (0 + 1) <= n :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hm1)) hpow
  have hg := gd_of (32 * (M + 1) * k + 1) k M hk (Nat.le_refl _) 0 n M hcn (Nat.le_refl M)
  have hli := li_ge (32 * (M + 1) * k + 1) hc1 0 n _ hpow
  have hs := dm_spec (k + 2) hk2 (Li (dv (32 * (M + 1) * k + 1)) 0 n)
  have hq : 2 * C * 2 ^ 1 * d <= dv (k + 2) (Li (dv (32 * (M + 1) * k + 1)) 0 n) :=
    dv_ge (k + 2) hk2 _ _ hli
  exact savingsP k hk _ _ 0 b f n M ⟨hl, hO, hM⟩ hg C _ _ d hd
    (hs.1.trans (a9 (k + 2) _ _)) hq

end Found.Pnp538

#print axioms Found.Pnp538.a9
#print axioms Found.Pnp538.depth1_count
