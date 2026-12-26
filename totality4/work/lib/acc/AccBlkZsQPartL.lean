/-
  lib/acc/AccBlkZsQPartL.lean — T46 shared library, P vs NP cell 5' (round 1029, wall W60: linear-loss blocks).
  AccBlkZsQPart.blocks_zsq with the zero-sum blocks of AccBlkZsQL.blk_zs_qL: chunks of MzL p s = p (10s+1) inputs,
  for s = |Bd| bad gates with 10s+1 <= p (q = p + 1 prime), give the four block hypotheses of the depth induction
  with loss p (10s+1) instead of p (2s+1)(s+1) (blocks_zsqL). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkZsQPart
import lib.acc.AccBlkZsQL
namespace LibAccBlkZsQPartL
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDepModP (natS)
open LibAccDep2Sep (gsum cntS selF sel_spec cnt_lt)
open LibAccDep2Sub (lnz lnz_lt lnz_spec)
open LibAccBlockSub (colsum)
open LibAccOrDav (sw_false sw_blocks natS_eq)
open LibAccBlkZsQPart (colsum_sw dm dv_lt blZ blZ_in blZ_out natS_single sw_md6 colsum_chunk)
def MzL (p s : Nat) : Nat := p * (10 * s + 1)

/-- **Blocks of size 1 mod q with zero-sum bad columns, loss p (10s+1).** -/
theorem blocks_zsqL (p : Nat) (hp : LibZp.Prime1 p) (n R : Nat) (ab : Nat → Nat → Nat) (Bd : Nat → Bool)
    (hB : 10 * cntS Bd R + 1 ≤ p)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j') :
    ∃ Y : Nat → Nat → Bool, ∃ kt : Nat → Nat,
      n < (dv (MzL p (cntS Bd R)) n + 1) * (MzL p (cntS Bd R)) ∧
      (∀ j, blZ (MzL p (cntS Bd R)) Y n j ≤ dv (MzL p (cntS Bd R)) n) ∧ (0 < dv (MzL p (cntS Bd R)) n → ∀ t, t < R → kt t < dv (MzL p (cntS Bd R)) n) ∧
      (∀ t, t < R → ∀ k, k < dv (MzL p (cntS Bd R)) n → k ≠ kt t → md 6 (colsum (ab t) (blZ (MzL p (cntS Bd R)) Y n) n k) = 0) ∧
      (∀ k, k < dv (MzL p (cntS Bd R)) n → md (p + 1) (colsum (fun _ => 1) (blZ (MzL p (cntS Bd R)) Y n) n k) = md (p + 1) 1) := by
  have ppos : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos _) hB
  have Mpos : 0 < (MzL p (cntS Bd R)) := Nat.mul_pos ppos (Nat.succ_pos _)
  obtain ⟨Y, hY⟩ := LibAccSDav6.famT (fun c (y : Nat → Bool) =>
      (∀ j, j < cntS Bd R → md 6 (sw (fun i => ab (selF Bd R j) (c * (MzL p (cntS Bd R)) + i)) y (MzL p (cntS Bd R))) = 0) ∧
      md (p + 1) (sw (fun _ => 1) y (MzL p (cntS Bd R))) = md (p + 1) 1)
    (fun c => LibAccBlkZsQL.blk_zs_qL p hp (cntS Bd R) hB (fun i j => ab (selF Bd R j) (c * (MzL p (cntS Bd R)) + i))) (fun _ => false)
    (dv (MzL p (cntS Bd R)) n)
  have s := LibMod.spec (MzL p (cntS Bd R)) n
  have hKn : dv (MzL p (cntS Bd R)) n * (MzL p (cntS Bd R)) ≤ n :=
    Nat.le_trans (Nat.le_of_eq (show dv (MzL p (cntS Bd R)) n * (MzL p (cntS Bd R)) = (MzL p (cntS Bd R)) * dv (MzL p (cntS Bd R)) n by lib_nat))
      (Nat.le_trans (Nat.le_add_right _ (md (MzL p (cntS Bd R)) n)) (Nat.le_of_eq s.symm))
  refine ⟨Y, fun t => cond (Bd t) 0 (cond (Nat.blt (dv (MzL p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (MzL p (cntS Bd R)) n))
      (dv (MzL p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) 0), ?_, ?_, ?_, ?_, ?_⟩
  · have h := Nat.add_lt_add_left (md_lt Mpos n) ((MzL p (cntS Bd R)) * dv (MzL p (cntS Bd R)) n)
    rw [← s] at h
    rw [Nat.succ_mul, Nat.mul_comm (dv (MzL p (cntS Bd R)) n) (MzL p (cntS Bd R))]; exact h
  · intro j
    show cond (Nat.blt j (dv (MzL p (cntS Bd R)) n * (MzL p (cntS Bd R))) && Y (dv (MzL p (cntS Bd R)) j) (md (MzL p (cntS Bd R)) j)) (dv (MzL p (cntS Bd R)) j + 1) 0 ≤ dv (MzL p (cntS Bd R)) n
    cases hb : Nat.blt j (dv (MzL p (cntS Bd R)) n * (MzL p (cntS Bd R)))
    · exact Nat.zero_le _
    · cases Y (dv (MzL p (cntS Bd R)) j) (md (MzL p (cntS Bd R)) j)
      · exact Nat.zero_le _
      · exact dv_lt (MzL p (cntS Bd R)) _ j (Nat.le_of_ble_eq_true hb)
  · intro hK t _
    show cond (Bd t) 0 (cond (Nat.blt (dv (MzL p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (MzL p (cntS Bd R)) n))
      (dv (MzL p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) 0) < dv (MzL p (cntS Bd R)) n
    cases Bd t
    · cases hb2 : Nat.blt (dv (MzL p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (MzL p (cntS Bd R)) n)
      · exact hK
      · exact Nat.le_of_ble_eq_true hb2
    · exact hK
  · intro t ht k hk hne
    have hne' : k ≠ cond (Bd t) 0 (cond (Nat.blt (dv (MzL p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (MzL p (cntS Bd R)) n))
      (dv (MzL p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) 0) := hne
    rw [colsum_chunk (MzL p (cntS Bd R)) Mpos Y (ab t) n k hk]
    cases hBd : Bd t
    · rw [hBd] at hne'
      apply sw_md6
      intro i hi _
      have hlt : k * (MzL p (cntS Bd R)) + i < n := by
        have h1 : k * (MzL p (cntS Bd R)) + i < k * (MzL p (cntS Bd R)) + (MzL p (cntS Bd R)) := Nat.add_lt_add_left hi _
        rw [← Nat.succ_mul] at h1
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hk) hKn)
      refine lnz_spec (fun _ => true) (ab t) n (fun j j' hj hj' _ _ => hgood t hBd ht j j' hj hj') (k * (MzL p (cntS Bd R)) + i) hlt rfl ?_
      intro e
      have d1 := (dm (MzL p (cntS Bd R)) k i hi).1
      rw [e] at d1
      rw [d1, LibAccSignQ.blt_lt hk] at hne'
      exact hne' rfl
    · have c := (hY k hk).1 (cntS Bd t) (cnt_lt Bd t R hBd ht)
      have c' : md 6 (sw (fun i => ab (selF Bd R (cntS Bd t)) (k * (MzL p (cntS Bd R)) + i)) (Y k) (MzL p (cntS Bd R))) = 0 := c
      rw [sel_spec Bd t hBd R ht] at c'
      exact c'
  · intro k hk
    rw [colsum_chunk (MzL p (cntS Bd R)) Mpos Y _ n k hk]
    exact (hY k hk).2


end LibAccBlkZsQPartL

#print axioms LibAccBlkZsQPartL.MzL
#print axioms LibAccBlkZsQPartL.blocks_zsqL
