/-
  lib/acc/AccFreeBlk.lean — T46 shared library (P vs NP cell 5' round 1738, free blocks of the large-only reduction).
  For a layered circuit L (every gate reads at most f inputs below N = B nb, gate indices below G <= N) with K outputs,
  the greedy free set of the block supports supD (LibAccDepSupB) over nb blocks of B bits satisfies
    nb (T + 1) <= |R| (T + 1)^2 + K (f^D)^2        (free_blocks, D = |L|),
  combining LibAccSmallLayer.small_layer, LibAccFreeCount.q_le_len and LibAccDepSize.dep_size: a block support has at
  most as many blocks as the bit support has bits (blk_le_bits), and that is at most f^D (supD_size).
    sm_sumN, sm_shift, blk_le_bits, beq_one, supD_size, len_supDL, memF_supDL, free_blocks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepSupB
import lib.acc.AccDepSize
import lib.acc.AccFreeCount

namespace LibAccFreeBlk
set_option autoImplicit false
open LibAccPrune (sm bI sm_le sm_one)
open LibAccNorHit (sumN)
open LibAccW5Reach (orN)
open LibAccSmallLayer (MemF chosenL)
open LibAccDepSup (depB)
open LibAccDepSupB (supD supDL)

theorem sm_sumN (f : Nat → Nat) : ∀ n, sm f n = sumN f n
  | 0 => rfl
  | n + 1 => by
    show sm f n + f n = sumN f n + f n
    rw [sm_sumN f n]

theorem sm_shift (f : Nat → Nat) (a : Nat) : ∀ k, sm f (a + k) = sm f a + sm (fun j => f (a + j)) k
  | 0 => rfl
  | k + 1 => by
    show sm f (a + k) + f (a + k) = sm f a + (sm (fun j => f (a + j)) k + f (a + k))
    rw [sm_shift f a k, Nat.add_assoc]

/-- a block support has at most as many blocks as the bit support has bits. -/
theorem blk_le_bits (g : Nat → Bool) (B : Nat) : ∀ nb,
    sm (fun b => bI (orN (fun j => g (B * b + j)) B)) nb ≤ sm (fun t => bI (g t)) (B * nb)
  | 0 => Nat.zero_le _
  | nb + 1 => by
    show sm (fun b => bI (orN (fun j => g (B * b + j)) B)) nb + bI (orN (fun j => g (B * nb + j)) B) ≤
      sm (fun t => bI (g t)) (B * nb + B)
    rw [sm_shift (fun t => bI (g t)) (B * nb) B]
    exact Nat.add_le_add (blk_le_bits g B nb) (LibAccDepSize.orN_le (fun j => g (B * nb + j)) B)

theorem beq_one (i N : Nat) : sm (fun t => bI (Nat.beq i t)) N ≤ 1 :=
  sm_one (fun t => Nat.beq i t) N (fun u1 u2 _ _ h1 h2 =>
    (Nat.eq_of_beq_eq_true h1).symm.trans (Nat.eq_of_beq_eq_true h2))

/-- **supD_size**: the block support of an output has at most f^D blocks. -/
theorem supD_size (G B nb f : Nat) (hGN : G ≤ B * nb) (L : List LibAccDepGen.Lay) (i : Nat)
    (hf : LibAccDepSize.fanOK (B * nb) f L) : LibAccFreeCount.sq (supD G L B i) nb ≤ f ^ L.length := by
  show sumN (fun b => cond (supD G L B i b) 1 0) nb ≤ _
  rw [← sm_sumN]
  refine Nat.le_trans (blk_le_bits (fun t => depB G L i t) B nb) ?_
  refine Nat.le_trans (LibAccDepSize.dep_size G (B * nb) f hGN L i hf) ?_
  have h1 := Nat.mul_le_mul_left (f ^ L.length) (beq_one i (B * nb))
  rw [Nat.mul_one] at h1
  exact h1

theorem len_supDL (G : Nat) (L : List LibAccDepGen.Lay) (B : Nat) : ∀ K, (supDL G L B K).length = K
  | 0 => rfl
  | K + 1 => by
    show (supDL G L B K).length + 1 = K + 1
    rw [len_supDL G L B K]

theorem memF_supDL (G : Nat) (L : List LibAccDepGen.Lay) (B : Nat) (g : Nat → Bool) : ∀ K,
    MemF g (supDL G L B K) → ∃ i, i < K ∧ g = supD G L B i
  | 0, h => absurd h (fun x => x)
  | K + 1, h => match h with
    | Or.inl e => ⟨K, Nat.lt_succ_self K, e⟩
    | Or.inr hm => match memF_supDL G L B g K hm with
      | ⟨i, hi, e⟩ => ⟨i, Nat.lt_succ_of_lt hi, e⟩

/-- **free_blocks**: the greedy free blocks R of the K output supports satisfy
    nb (T + 1) <= |R| (T + 1)^2 + K (f^D)^2. -/
theorem free_blocks (G B nb f K T : Nat) (hGN : G ≤ B * nb) (L : List LibAccDepGen.Lay)
    (hf : LibAccDepSize.fanOK (B * nb) f L) :
    nb * (T + 1) ≤ (chosenL (supDL G L B K) nb T nb).length * (T + 1) * (T + 1) + K * (f ^ L.length * f ^ L.length) := by
  have q := LibAccFreeCount.q_le_len nb (f ^ L.length) (supDL G L B K) (fun g hm =>
    match memF_supDL G L B g K hm with
    | ⟨i, _, e⟩ => by rw [e]; exact supD_size G B nb f hGN L i hf)
  rw [len_supDL G L B K] at q
  exact Nat.le_trans (LibAccSmallLayer.small_layer (supDL G L B K) nb T) (Nat.add_le_add_left q _)

end LibAccFreeBlk

#print axioms LibAccFreeBlk.sm_sumN
#print axioms LibAccFreeBlk.sm_shift
#print axioms LibAccFreeBlk.blk_le_bits
#print axioms LibAccFreeBlk.beq_one
#print axioms LibAccFreeBlk.supD_size
#print axioms LibAccFreeBlk.len_supDL
#print axioms LibAccFreeBlk.memF_supDL
#print axioms LibAccFreeBlk.free_blocks
