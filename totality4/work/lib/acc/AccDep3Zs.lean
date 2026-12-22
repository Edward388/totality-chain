import lib.acc.AccZsMerge
import lib.acc.AccDep3Pred
/-
  lib/acc/AccDep3Zs.lean — T46 shared library, P vs NP cell 5' (round 402, wall W60/depth 3: zero-sum blocks).
  The depth-3 bound of AccDep3Pred with the equal-column blocks (loss 6^s) replaced by zero-sum blocks (polynomial
  loss). Bad bottom gates (predicate Bd, s = cntS Bd R of them) give columns G j i = ab (selF Bd R i) j; the inputs
  are cut into K0 windows of L = 10(s+1) with a zero-sum block in each (AccZsBlk), the blocks of size exactly w
  (class E) are merged c at a time (AccZsMerge) with c w = 1 mod q, and every good bottom gate (at most one nonzero
  weight mod 6) is nonzero on one merged block only. With K = (grp E c K0).1 merged blocks, a depth-3 MOD_6 circuit
  computing MOD_q has 2KJ ≤ 8(12+2Q) W_m + K middle wires when 8(12+2Q) 2^J ≤ K (dep3_zs).
    wb_le, bad_zero, dep3_zs
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Zs
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS selF sel_spec cnt_lt)
open LibAccDep2Sub (lnz lnz_lt lnz_spec)
open LibAccHashAvg (cX)
open LibAccBlockSub (colsum)
open LibAccBlockMake (grp)
open LibAccDep3Bot (ktf kt_lt good_h0)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm dep3_mid)
open LibAccZsBlk (wb zbl zs_blocks)
open LibAccZsMerge (mg mg_le mg_zero mg_size)

theorem wb_le (sel : Nat → Nat → Bool) (L K j : Nat) : wb sel L K j ≤ K := by
  show cond (Nat.blt (LibMod.dv L j) K && sel (LibMod.dv L j) (md L j)) (LibMod.dv L j + 1) 0 ≤ K
  cases hb : Nat.blt (LibMod.dv L j) K with
  | false => exact Nat.zero_le K
  | true =>
    cases sel (LibMod.dv L j) (md L j) with
    | false => exact Nat.zero_le K
    | true => exact Nat.le_of_ble_eq_true hb

/-- the bad-gate columns. -/
def Gc (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) : Nat → Nat → Nat := fun j i => ab (selF Bd R i) j

/-- raw zero-sum window blocks. -/
def bwZ (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (K0 : Nat) : Nat → Nat :=
  wb (zbl (cntS Bd R) (Gc Bd R ab)) (10 * (cntS Bd R + 1)) K0

/-- blocks of size w. -/
def Ew (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (K0 n w : Nat) : Nat → Bool :=
  fun k => Nat.beq (colsum (fun _ => 1) (bwZ Bd R ab K0) n k) w

/-- merged blocks. -/
def blZ (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (K0 n w c : Nat) : Nat → Nat :=
  mg (bwZ Bd R ab K0) (Ew Bd R ab K0 n w) c K0

def KZ (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (K0 n w c : Nat) : Nat := (grp (Ew Bd R ab K0 n w) c K0).1

def ktZ (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (K0 n w c t : Nat) : Nat :=
  cond (Bd t) 0 (ktf (blZ Bd R ab K0 n w c) (lnz (fun _ => true) (ab t) n))

/-- a bad gate is zero-sum on every merged block. -/
theorem bad_zero (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (K0 n w c t k : Nat) (hb : Bd t = true)
    (ht : t < R) (hn : 10 * (cntS Bd R + 1) * K0 ≤ n) :
    md 6 (colsum (ab t) (blZ Bd R ab K0 n w c) n k) = 0 := by
  apply mg_zero (bwZ Bd R ab K0) (Ew Bd R ab K0 n w) c K0 n k (ab t) (fun j _ => wb_le _ _ K0 j)
  intro k' hk'
  have z := zs_blocks (cntS Bd R) (Gc Bd R ab) K0 n k' hk' hn (cntS Bd t)
    (Nat.lt_succ_of_lt (cnt_lt Bd t R hb ht))
  have z' : md 6 (colsum (fun j => ab (selF Bd R (cntS Bd t)) j) (bwZ Bd R ab K0) n k') = 0 := z
  rw [sel_spec Bd t hb R ht] at z'
  exact z'

/-- **Depth-3 bound with zero-sum blocks.** -/
theorem dep3_zs (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r K0 w c : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hn0 : 0 < n) (hn : 10 * (cntS Bd R + 1) * K0 ≤ n) (hc0 : 0 < c)
    (hcw : md (Q + 1) (c * w) = md (Q + 1) 1)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (J : Nat) (hJ : 8 * (12 + 2 * Q) * 2 ^ J ≤ KZ Bd R ab K0 n w c) :
    2 * KZ Bd R ab K0 n w c * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + KZ Bd R ab K0 n w c := by
  cases hK : KZ Bd R ab K0 n w c with
  | zero =>
    rw [hK] at hJ
    exact absurd hJ (Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.lt_of_lt_of_le (by decide : 0 < 12) (Nat.le_add_right 12 _))) (LibAccScaleSum.pow2_pos J)))
  | succ m =>
    rw [hK] at hJ
    have hbw : ∀ j, j < n → bwZ Bd R ab K0 j ≤ K0 := fun j _ => wb_le _ _ K0 j
    have hbl : ∀ j, blZ Bd R ab K0 n w c j ≤ m + 1 := by
      intro j
      have := mg_le (bwZ Bd R ab K0) (Ew Bd R ab K0 n w) c K0 j
      show mg (bwZ Bd R ab K0) (Ew Bd R ab K0 n w) c K0 j ≤ m + 1
      rw [← hK]; exact this
    have hKle : ∀ k, k < m + 1 → k < (grp (Ew Bd R ab K0 n w) c K0).1 := by
      intro k hk; show k < KZ Bd R ab K0 n w c; rw [hK]; exact hk
    apply dep3_mid Q h6 n R r m ab hb wm hm T (blZ Bd R ab K0 n w c) (ktZ Bd R ab K0 n w c) J hJ hc
    · intro j _; exact hbl j
    · intro t _
      show cond (Bd t) 0 (ktf (blZ Bd R ab K0 n w c) (lnz (fun _ => true) (ab t) n)) < m + 1
      cases Bd t
      · exact kt_lt (blZ Bd R ab K0 n w c) n (m + 1) _ (fun j _ => hbl j) (Nat.succ_pos m)
          (lnz_lt (fun _ => true) (ab t) n hn0)
      · exact Nat.succ_pos m
    · intro t ht k hk hne
      cases hB : Bd t
      · have e : ktZ Bd R ab K0 n w c t = ktf (blZ Bd R ab K0 n w c) (lnz (fun _ => true) (ab t) n) := by
          show cond (Bd t) 0 _ = _
          rw [hB]; rfl
        rw [e] at hne
        exact good_h0 (ab t) (blZ Bd R ab K0 n w c) n (m + 1) _ (lnz_lt (fun _ => true) (ab t) n hn0)
          (fun j hj hne' => lnz_spec (fun _ => true) (ab t) n
            (fun j1 j2 h1 h2 _ _ n1 n2 => hgood t hB ht j1 j2 h1 h2 n1 n2) j hj rfl hne') k hk hne
      · exact bad_zero Bd R ab K0 n w c t k hB ht hn
    · intro k hk
      rw [← hcw]
      exact mg_size (Q + 1) (Nat.succ_pos Q) (bwZ Bd R ab K0) (Ew Bd R ab K0 n w) c K0 n k w hc0 hbw (hKle k hk)
        (fun k' _ hE => by rw [LibMod.beq_true hE])

end LibAccDep3Zs

#print axioms LibAccDep3Zs.wb_le
#print axioms LibAccDep3Zs.bad_zero
#print axioms LibAccDep3Zs.dep3_zs
