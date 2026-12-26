/-
  lib/acc/AccW66BlocksD.lean — T46 shared library, P vs NP cell 5' (round 1325, parity-tracking units from blocks).
  w66_blocksD: AccW66Blocks.w66_blocks for large gates with tracking bits (AccParCirc.GD): pairwise disjoint blocks
  of at most S inputs below n, m (2k+1) of them, each of odd size and with mod-2 weight sum d at every large gate (d
  its tracking bit), give m (t+1) <= sumDeg G ps + 11 (t D + 2)(t + 1). Placement AccW66Blocks.posB, then
  AccParFam.w66_unitsSD. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccParFam
import lib.acc.AccW66Blocks
namespace LibAccW66BlocksD
open LibMod (md dv)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Shrink (supp nthD cntX supp_all supp_desc len_supp nth_all nth_inj)
open LibAccF2Dep (sumN_congr)
open LibAccParCirc (GD prj)
open LibAccUnitBlkD (wD dD)
open LibAccW66Blocks (sl posB bkB slot_sum sL_supp sumN_congr_lt sl_lt posB_inj idx_eq)

/-- **w66_blocksD.** -/
theorem w66_blocksD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G)
    (S m : Nat) (hS : 0 < S) (B : Nat → Nat → Bool)
    (hdisj : ∀ b b' q, b ≠ b' → B b q = true → B b' q = false)
    (hcard : ∀ b, cntX (B b) n ≤ S)
    (hz : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun q => cond (B ((2 * L.length + 1) * j + C) q) 1 0 * wAt (wD L t) q) n) = md 2 (dD L t))
    (ho : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (cntX (B ((2 * L.length + 1) * j + C)) n) = 1) :
    ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      ∀ t : Nat, m * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  let W := 2 * L.length + 1
  have hlen : ∀ b, (supp (B b) n).length ≤ S := fun b => by rw [len_supp]; exact hcard b
  have hslot : ∀ j C p, p < S → posB n S B (S * W * j + (S * C + p)) =
      cond (sl p (supp (B (W * j + C)) n).length) (nthD (supp (B (W * j + C)) n) p) (n + (S * W * j + (S * C + p))) := by
    intro j C p hp
    unfold posB
    rw [idx_eq, LibAccBlkSum.blk_md S _ p hp, LibAccBlkSum.blk_dv S _ p hp]
  refine LibAccParFam.w66_unitsSD n L G psi hc x hx D hfan S m (posB n S B) (posB_inj n S B hdisj _)
    (bkB n W B) (fun j C p => by unfold bkB; cases sl p _ <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1)
    (fun j C t hj hC ht => ?_) (fun j C hj hC => ?_) (fun j i hj hi hb0 => ?_)
  · have e : sumN (fun p => bkB n W B j C p * wAt (wD L t) (posB n S B (S * (2 * L.length + 1) * j + (S * C + p)))) S =
        sumN (fun p => cond (sl p (supp (B (W * j + C)) n).length) 1 0 * wAt (wD L t) (nthD (supp (B (W * j + C)) n) p)) S := by
      refine sumN_congr_lt _ _ S (fun p hp => ?_)
      show cond (sl p (supp (B (W * j + C)) n).length) 1 0 * wAt (wD L t) (posB n S B (S * W * j + (S * C + p))) = _
      rw [hslot j C p hp]
      cases sl p (supp (B (W * j + C)) n).length
      · show 0 * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
      · rfl
    rw [e, slot_sum _ _ S (hlen _), sL_supp]
    exact hz j C t hj hC ht
  · have e : sumN (bkB n W B j C) S = sumN (fun p => cond (sl p (supp (B (W * j + C)) n).length) 1 0 * (fun _ => 1) (nthD (supp (B (W * j + C)) n) p)) S :=
      sumN_congr _ _ (fun p => (Nat.mul_one _).symm) S
    rw [e, slot_sum (fun _ => 1) _ S (hlen _), sL_supp]
    have := ho j C hj hC
    unfold cntX at this
    rw [sumN_congr _ (fun q => cond (B (W * j + C) q) 1 0) (fun q => Nat.mul_one _) n]
    exact this
  · have hmd : md S i < S := LibMod.md_lt hS i
    have hi2 : S * W * j + i = S * W * j + (S * dv S i + md S i) := by rw [← LibMod.spec S i]
    rw [hi2, hslot j (dv S i) (md S i) hmd]
    have hb1 : sl (md S i) (supp (B (W * j + dv S i)) n).length = true := by
      cases e : sl (md S i) (supp (B (W * j + dv S i)) n).length
      · exact absurd (show bkB n W B j (dv S i) (md S i) = 0 by unfold bkB; rw [e]; rfl) hb0
      · rfl
    rw [hb1]
    exact (nth_all _ _ (supp_all (B (W * j + dv S i)) n) (sl_lt _ _ hb1)).1

end LibAccW66BlocksD

#print axioms LibAccW66BlocksD.w66_blocksD
