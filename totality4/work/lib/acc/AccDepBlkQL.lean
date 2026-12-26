/-
  lib/acc/AccDepBlkQL.lean — T46 shared library, P vs NP cell 5' (round 1030, wall W60: block step with linear loss).
  AccDepBlkQ.blk_existQ with AccBlkZsQPartL.blocks_zsqL: for a circuit of any depth computing MOD_q (q = p + 1 prime)
  and s big bottom gates with 10s+1 <= p, the restricted circuit and blocks satisfy n <= 2 (D0+1) (K0+1) p (10s+1)
  (blk_existQL). lin_mono: 10a+1 is monotone. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepBlk
import lib.acc.AccBlkZsQPart
import lib.acc.AccBlkZsQPartL
namespace LibAccDepBlkQL
set_option autoImplicit false
open LibMod (md dv)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashAvg (cX)
open LibAccBlockSub (colsum)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDep3Sub (abX BdX sub_good)
open LibAccIndep (GX greedy_size)
open LibAccDep3Indep (cfl)
open LibAccDep3Avg (Yd cnt_compl markov deg_sub)
open LibAccDep3Sq (deg_sum)
open LibAccDep3Big (abG bad_sub cnt_le_of)
open LibAccDep3BigSq (half_ok)
open LibAccDep3Fan (Bth sq_small big_cnt)
open LibAccDepGen (Lay outT)
open LibAccDepBlk (sub_circL n1 ab1 X2 n2 ab2 B2)
open LibAccBlkZsQPart (blZ)
open LibAccBlkZsQPartL (MzL blocks_zsqL)

theorem lin_mono {a b : Nat} (h : a ≤ b) : 10 * a + 1 ≤ 10 * b + 1 :=
  Nat.succ_le_succ (Nat.mul_le_mul_left 10 h)

/-- **Block step for any depth, zero-sum blocks of size 1 mod a prime q = p + 1, linear loss p (10s+1).** -/
theorem blk_existQL (p : Nat) (hp : LibZp.Prime1 p) (n R r D0 θ0 : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay)
    (T : Nat → Bool)
    (hB : 10 * cntS (Bth ab n θ0) R + 1 ≤ p)
    (hW0 : 2 * (θ0 * gsum (fun t => cX (Ns ab t) n) R) ≤ (D0 + 1) * n)
    (hc : ∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0) :
    (θ0 + 1) * cntS (Bth ab n θ0) R ≤ gsum (fun t => cX (Ns ab t) n) R ∧
    ∃ n' : Nat, ∃ ab' : Nat → Nat → Nat, ∃ K0 : Nat, ∃ bl kt : Nat → Nat,
      (∀ y, outT T r L (fun t => bv n' ab' hb t y) = Nat.beq (md (p + 1) (sw (fun _ => 1) y n')) 0) ∧
      n ≤ 2 * ((D0 + 1) * ((K0 + 1) * MzL p (cntS (Bth ab n θ0) R))) ∧
      (0 < K0 → (∀ j, j < n' → bl j ≤ K0) ∧ (∀ t, t < R → kt t < K0) ∧
        (∀ t, t < R → ∀ k, k < K0 → k ≠ kt t → md 6 (colsum (ab' t) bl n' k) = 0) ∧
        (∀ k, k < K0 → md (p + 1) (colsum (fun _ => 1) bl n' k) = md (p + 1) 1)) := by
  refine ⟨big_cnt ab n θ0 R, ?_⟩
  have hc1 := sub_circL p n r ab hb L T (Yd (abG (Bth ab n θ0) ab) R n D0) hc
  have hc2 := sub_circL p (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) r
    (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab) hb L T
    (GX (cfl (abG (Bth ab n θ0) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab)) R)) hc1
  have hcnt := cnt_le_of _ (Bth ab n θ0) R
    (fun t ht hb' => bad_sub (Bth ab n θ0) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab) R
      (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) t ht hb')
  obtain ⟨Y, kt, hsz, hbl, hkt, hcol, hone⟩ := blocks_zsqL p hp (n2 ab n R D0 θ0) R (ab2 ab n R D0 θ0) (B2 ab n R D0 θ0)
    (Nat.le_trans (lin_mono hcnt) hB)
    (fun t hB' _ => sub_good (GX (cfl (abG (Bth ab n θ0) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab)) R))
      (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) (abX (Yd (abG (Bth ab n θ0) ab) R n D0) n ab) t hB')
  refine ⟨n2 ab n R D0 θ0, ab2 ab n R D0 θ0, dv (MzL p (cntS (B2 ab n R D0 θ0) R)) (n2 ab n R D0 θ0),
    blZ (MzL p (cntS (B2 ab n R D0 θ0) R)) Y (n2 ab n R D0 θ0), kt, hc2, ?_, ?_⟩
  · have hM : MzL p (cntS (B2 ab n R D0 θ0) R) ≤ MzL p (cntS (Bth ab n θ0) R) :=
      Nat.mul_le_mul_left p (lin_mono hcnt)
    have hs := Nat.le_trans (Nat.le_of_lt hsz) (Nat.mul_le_mul_left _ hM)
    have hn1 := Nat.le_trans (greedy_size _ (cntS (Yd (abG (Bth ab n θ0) ab) R n D0) n) D0
        (fun i hi => deg_sub (abG (Bth ab n θ0) ab) R n D0 i hi))
      (Nat.mul_le_mul_left (D0 + 1) hs)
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
  · intro _
    exact ⟨fun j _ => hbl j, hkt (by assumption), hcol, hone⟩


end LibAccDepBlkQL

#print axioms LibAccDepBlkQL.lin_mono
#print axioms LibAccDepBlkQL.blk_existQL
