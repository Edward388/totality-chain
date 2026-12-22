import lib.acc.AccDepGen
import lib.acc.AccDep4Pred
import lib.acc.AccDep3Fan
/-
  lib/acc/AccDepBlk.lean — T46 shared library, P vs NP cell 5' (round 418, wall W60: the block step for any depth).
  sub_circL: restricting a circuit of any depth (layers L) to a set X of inputs keeps it computing MOD_q.
  blk_exist: for a circuit with bottom (ab, hb) and layers L computing MOD_q on n inputs, and Bd = the bottom gates
  with more than θ0 nonzero weights, if 2 θ0 W_b ≤ (D0+1) n then (θ0+1)|Bd| ≤ W_b and there are a restricted circuit
  (n', ab', same hb and L) computing MOD_q and blocks (bl, kt, K0) with n ≤ 2 (D0+1) 6^{|Bd|} (6uK0+6u) that meet
  the four substitution hypotheses of AccDepGen.red_gen when K0 > 0.
    sub_circL, blk_exist
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDepBlk
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep2Sub (emb sw_emb)
open LibAccHashAvg (cX)
open LibAccBlockSub (colsum)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDep3Pred (KbP blP ktP)
open LibAccDep3Sub (abX BdX bv_emb sub_good size_sub)
open LibAccIndep (GX greedy_size)
open LibAccDep3Indep (cfl)
open LibAccDep3Avg (Yd cnt_compl markov deg_sub)
open LibAccDep3Sq (deg_sum)
open LibAccDep3Big (abG bad_sub cnt_le_of pow6_mono)
open LibAccDep3BigSq (half_ok)
open LibAccDep3Fan (Bth sq_small big_cnt)
open LibAccDep4Pred (blocks_pred)
open LibAccDepGen (Lay up outT up_congr)

/-- the low-conflict inputs, their count and the restricted weights. -/
def n1 (ab : Nat → Nat → Nat) (n R D0 θ0 : Nat) : Nat := cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n
def ab1 (ab : Nat → Nat → Nat) (n R D0 θ0 : Nat) : Nat → Nat → Nat := abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab
/-- the greedy independent set inside them, its count, the weights and the bad gates. -/
def X2 (ab : Nat → Nat → Nat) (n R D0 θ0 : Nat) : Nat → Bool := GX (cfl (abG (Bth ab n θ0) (ab1 ab n R D0 θ0)) R)
def n2 (ab : Nat → Nat → Nat) (n R D0 θ0 : Nat) : Nat := cntS (X2 ab n R D0 θ0) (n1 ab n R D0 θ0)
def ab2 (ab : Nat → Nat → Nat) (n R D0 θ0 : Nat) : Nat → Nat → Nat :=
  abX (X2 ab n R D0 θ0) (n1 ab n R D0 θ0) (ab1 ab n R D0 θ0)
def B2 (ab : Nat → Nat → Nat) (n R D0 θ0 : Nat) : Nat → Bool := BdX (X2 ab n R D0 θ0) (n1 ab n R D0 θ0) (ab1 ab n R D0 θ0)
def K0 (ab : Nat → Nat → Nat) (n R D0 θ0 u : Nat) : Nat := KbP (B2 ab n R D0 θ0) R (ab2 ab n R D0 θ0) (n2 ab n R D0 θ0) u

theorem sub_circL (Q n r : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∀ y, outT T r L (fun t => bv (cntS X n) (abX X n ab) hb t y)
      = Nat.beq (md (Q + 1) (sw (fun _ => 1) y (cntS X n))) 0 := by
  intro y
  have e : gsum (up L (fun t => bv n ab hb t (emb X y))) r = gsum (up L (fun t => bv (cntS X n) (abX X n ab) hb t y)) r :=
    gsum_congr _ _ r (fun i _ => up_congr L _ _ (fun t => bv_emb X n ab hb t y) i)
  show T (md 6 (gsum (up L (fun t => bv (cntS X n) (abX X n ab) hb t y)) r)) = _
  rw [← e]
  exact (hc (emb X y)).trans (by rw [sw_emb])

/-- **Block step for any depth.** -/
theorem blk_exist (Q n R r u D0 θ0 : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool)
    (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hW0 : 2 * (θ0 * gsum (fun t => cX (Ns ab t) n) R) ≤ (D0 + 1) * n)
    (hc : ∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    (θ0 + 1) * cntS (Bth ab n θ0) R ≤ gsum (fun t => cX (Ns ab t) n) R ∧
    ∃ n' : Nat, ∃ ab' : Nat → Nat → Nat, ∃ K0 : Nat, ∃ bl kt : Nat → Nat,
      (∀ y, outT T r L (fun t => bv n' ab' hb t y) = Nat.beq (md (Q + 1) (sw (fun _ => 1) y n')) 0) ∧
      n ≤ 2 * ((D0 + 1) * (6 ^ cntS (Bth ab n θ0) R * (K0 * (6 * u) + 6 * u))) ∧
      (0 < K0 → (∀ j, j < n' → bl j ≤ K0) ∧ (∀ t, t < R → kt t < K0) ∧
        (∀ t, t < R → ∀ k, k < K0 → k ≠ kt t → md 6 (colsum (ab' t) bl n' k) = 0) ∧
        (∀ k, k < K0 → md (Q + 1) (colsum (fun _ => 1) bl n' k) = md (Q + 1) 1)) := by
  refine ⟨big_cnt ab n θ0 R, ?_⟩
  -- first restriction: low-conflict inputs
  have hc1 := sub_circL Q n r ab hb L T (Yd (abG (Bth ab n θ0) ab) R n D0) hc
  -- second restriction: greedy independent set
  have hc2 := sub_circL Q (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) r
    (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab) hb L T
    (GX (cfl (abG (Bth ab n θ0) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab)) R)) hc1
  refine ⟨n2 ab n R D0 θ0, ab2 ab n R D0 θ0, K0 ab n R D0 θ0 u, blP (B2 ab n R D0 θ0) R (ab2 ab n R D0 θ0) (n2 ab n R D0 θ0) u,
    ktP (B2 ab n R D0 θ0) R (ab2 ab n R D0 θ0) (n2 ab n R D0 θ0) u, hc2, ?_, ?_⟩
  · -- size
    have hs := size_sub (GX (cfl (abG (Bth ab n θ0) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab)) R))
      (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) R (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab) u hu0
    have hcnt := cnt_le_of _ (Bth ab n θ0) R
      (fun t ht hb' => bad_sub (Bth ab n θ0) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab) R
        (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) t ht hb')
    have hpow := match Nat.le.dest hcnt with
      | ⟨d, hd⟩ => hd ▸ pow6_mono _ d
    have hn1 := Nat.le_trans (greedy_size _ (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) D0
        (fun i hi => deg_sub (abG (Bth ab n θ0) ab) R n D0 i hi))
      (Nat.mul_le_mul_left (D0 + 1) (Nat.le_trans hs (Nat.mul_le_mul_right _ hpow)))
    have e := cnt_compl (Yd (abG (Bth ab n θ0) ab) R n D0) n
    refine half_ok n _ _ (Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_right hn1 _)) ?_
    have hm := markov (abG (Bth ab n θ0) ab) R n D0
    have hd := deg_sum (abG (Bth ab n θ0) ab) R n
    have hW := Nat.le_trans (Nat.mul_le_mul_left 2 (sq_small ab n θ0 R)) hW0
    have hY : (D0 + 1) * (2 * cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n) ≤ (D0 + 1) * n := by
      have e2 : (D0 + 1) * (2 * cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n)
          = 2 * ((D0 + 1) * cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n) := by
        generalize cntS (fun j => !Yd (abG (Bth ab n θ0) ab) R n D0 j) n = y
        lib_nat
      rw [e2]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hm hd)) hW
    exact Nat.le_of_mul_le_mul_left hY (Nat.succ_pos D0)
  · -- blocks
    intro hpos
    match hK : K0 ab n R D0 θ0 u, hpos with
    | 0, h => exact absurd h (Nat.lt_irrefl 0)
    | m + 1, _ =>
      exact blocks_pred Q (n2 ab n R D0 θ0) R u m (ab2 ab n R D0 θ0) (B2 ab n R D0 θ0) hu0 hu
        (fun t hB _ => sub_good (GX (cfl (abG (Bth ab n θ0) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab)) R))
          (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab) t hB) hK

end LibAccDepBlk

#print axioms LibAccDepBlk.sub_circL
#print axioms LibAccDepBlk.blk_exist
