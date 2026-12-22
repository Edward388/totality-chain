/-
  lib/acc/AccW4Sum.lean — T46 shared library, P vs NP cell 5' (wall W4 of work/PNP_MAG.md, the sum over blocks): the
  Nechiporuk ceiling n²/log n as one theorem. For any F reading only the variables below n, the m blocks inBi r i, and any
  pairwise-separated families Zs i, there are exponents e i with |Zs i| ≤ 2^(e i) and
      L · Σ_{i<m} e i ≤ n·n + L·m      whenever 1 ≤ L and 2^L ≤ n,
  so the Nechiporuk measure of every function is at most n²/L + m ≈ n²/log n: counting subfunctions (AccNechCount,
  AccNechED, AccSig3Exp) cannot give more than about n²/log n leaves.
    cntIn_sI, cntOut_le, blocks_sum   each variable below n lies in at most one block: Σ_i b_i ≤ n
    ratio                             2^b·L ≤ b·2^L for 1 ≤ b ≤ L
    blk_meas                          L·e_i ≤ n·b_i + L for e_i = 2^(b_i) (b_i < L) or the outside count (b_i ≥ L)
    w4_total                          the theorem above (AccNechCeil.ceil_in, ceil_out per block)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccShortRed

namespace LibAccW4Sum
open LibAccNechCeil LibAccNechED LibAccW5Sum

theorem cntIn_sI (inB : Nat → Bool) : ∀ n, cntIn inB n = sI (fun p => ind (inB p)) n
  | 0 => rfl
  | n + 1 => by
    show cntIn inB n + cond (inB n) 1 0 = sI (fun p => ind (inB p)) n + ind (inB n)
    rw [cntIn_sI inB n]; rfl

theorem cntOut_le (inB : Nat → Bool) : ∀ n, cntOut inB n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (cntOut_le inB n) (by cases inB n <;> decide)

theorem dswap (g : Nat → Nat → Nat) (m : Nat) : ∀ n,
    sI (fun i => sI (fun p => g i p) n) m = sI (fun p => sI (fun i => g i p) m) n
  | 0 => sI_zero m
  | n + 1 => by
    show sI (fun i => sI (fun p => g i p) n + g i n) m = sI (fun p => sI (fun i => g i p) m) n + sI (fun i => g i n) m
    rw [sI_add, dswap g m n]

theorem sI_le_n (f : Nat → Nat) (h : ∀ p, f p ≤ 1) : ∀ n, sI f n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sI_le_n f h n) (h n)

/-- **The blocks share the n variables.** -/
theorem blocks_sum (r m n : Nat) : sI (fun i => cntIn (inBi r i) n) m ≤ n := by
  rw [sI_congr _ _ (fun i => cntIn_sI (inBi r i) n) m, dswap (fun i p => ind (inBi r i p)) m n]
  exact sI_le_n _ (fun p => (one_blk (LibMod.dv r p) m).1) n

theorem ratio (b : Nat) (hb : 1 ≤ b) : ∀ d, 2 ^ b * (b + d) ≤ b * 2 ^ (b + d)
  | 0 => Nat.le_of_eq (Nat.mul_comm _ _)
  | d + 1 => by
    have ih := ratio b hb d
    have h1 : 2 ^ b ≤ 2 ^ b * (b + d) := Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le hb (Nat.le_add_right b d))
    show 2 ^ b * (b + d + 1) ≤ b * (2 ^ (b + d) * 2)
    have e1 : 2 ^ b * (b + d + 1) = 2 ^ b * (b + d) + 2 ^ b := by rw [Nat.left_distrib, Nat.mul_one]
    have e2 : b * (2 ^ (b + d) * 2) = b * 2 ^ (b + d) + b * 2 ^ (b + d) := by
      generalize 2 ^ (b + d) = q; lib_nat
    rw [e1, e2]
    exact Nat.add_le_add ih (Nat.le_trans h1 ih)

theorem pow_le_pow (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  match Nat.le.dest h with
  | ⟨d, hd⟩ => rw [← hd]; exact LibAccNechCount.pow_mono 1 a d

theorem sI_const (c : Nat) : ∀ m, sI (fun _ => c) m = c * m
  | 0 => by show 0 = c * 0; rw [Nat.mul_zero]
  | m + 1 => by show sI (fun _ => c) m + c = c * (m + 1); rw [sI_const c m, Nat.left_distrib, Nat.mul_one]

/-- the per-block exponent: the inside bound below L, the outside bound from L on. -/
def eB (inB : Nat → Bool) (n L : Nat) : Nat := cond (Nat.blt (cntIn inB n) L) (2 ^ cntIn inB n) (cntOut inB n)

theorem blk_meas (inB : Nat → Bool) (n L : Nat) (hL : 2 ^ L ≤ n) :
    L * eB inB n L ≤ n * cntIn inB n + L := by
  unfold eB
  cases h : Nat.blt (cntIn inB n) L with
  | true =>
    show L * 2 ^ cntIn inB n ≤ _
    have hlt : cntIn inB n < L := Nat.le_of_ble_eq_true h
    cases hb : cntIn inB n with
    | zero => show L * 1 ≤ n * 0 + L; rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl L
    | succ b' =>
      rw [hb] at hlt
      match Nat.le.dest (Nat.le_of_lt hlt) with
      | ⟨d, hd⟩ =>
        have hr := ratio (b' + 1) (Nat.succ_le_succ (Nat.zero_le _)) d
        rw [hd] at hr
        refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        rw [Nat.mul_comm L]
        exact Nat.le_trans hr (by rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ hL)
  | false =>
    show L * cntOut inB n ≤ _
    have hge : L ≤ cntIn inB n := match Nat.lt_or_ge (cntIn inB n) L with
      | Or.inl hl => by
        have h2 : Nat.blt (cntIn inB n) L = true := Nat.ble_eq_true_of_le hl
        rw [h] at h2; exact Bool.noConfusion h2
      | Or.inr hg => hg
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul hge (cntOut_le inB n)

/-- **W4: the Nechiporuk ceiling n²/log n, summed over the blocks.** -/
theorem w4_total (r m n L : Nat) (hL : 2 ^ L ≤ n) (F : (Nat → Bool) → Bool)
    (hF : ∀ x x', (∀ p, p < n → x p = x' p) → F x = F x') (Zs : Nat → List (Nat → Bool))
    (hp : ∀ i, i < m → LibAccNechSep.PW (Sub (inBi r i) F) (Zs i)) :
    ∃ e : Nat → Nat, (∀ i, i < m → (Zs i).length ≤ 2 ^ e i) ∧ L * sI e m ≤ n * n + L * m := by
  refine ⟨fun i => eB (inBi r i) n L, fun i hi => ?_, ?_⟩
  · have hc := nech_ceiling (inBi r i) F n hF (Zs i) (hp i hi)
    show (Zs i).length ≤ 2 ^ eB (inBi r i) n L
    unfold eB
    cases h : Nat.blt (cntIn (inBi r i) n) L with
    | true => exact hc.2
    | false => exact hc.1
  · rw [← sI_mul]
    refine Nat.le_trans (sI_mono _ _ (fun i => blk_meas (inBi r i) n L hL) m) ?_
    rw [sI_add, sI_mul, sI_const]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left n (blocks_sum r m n)) _

end LibAccW4Sum

#print axioms LibAccW4Sum.cntIn_sI
#print axioms LibAccW4Sum.cntOut_le
#print axioms LibAccW4Sum.dswap
#print axioms LibAccW4Sum.sI_le_n
#print axioms LibAccW4Sum.blocks_sum
#print axioms LibAccW4Sum.ratio
#print axioms LibAccW4Sum.pow_le_pow
#print axioms LibAccW4Sum.sI_const
#print axioms LibAccW4Sum.blk_meas
#print axioms LibAccW4Sum.w4_total
