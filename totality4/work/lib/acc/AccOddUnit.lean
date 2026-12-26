/-
  lib/acc/AccOddUnit.lean — T46 shared library, P vs NP cell 5' (round 1289, unit route for W66, see PNP_MAG 1288).
  odd_unit: take 2k+1 consecutive windows of S inputs of Z_6^k (vectors x i), and in window C a 0/1 block bk C
  of odd size whose sum is 0 mod 2 in every coordinate. Then there are disjoint +1 and -1 sets (pf, qf) with signed
  sum 0 mod 6 in every coordinate and odd total size: a big-gate neutral unit whose count step is odd.
  Proof: block vectors (mod-3 block sums) in F_3^k, odd_dep on 2k+1 blocks (AccOddDep), signs per block,
  Chinese remainders (AccBlkSum.crt6). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccJointZS
namespace LibAccOddUnit
open LibMod (md dv md_lt md_mul_r)
open LibAccCoverB (sumN)
open LibAccTernPar (sum_congr nz)
open LibAccJointZS (GP HM b2 b3 gh_le md_sum zsum two_pos three_pos)

/-- Mod-3 block vector of window C. -/
def U (S : Nat) (x : Nat → Nat → Nat) (bk : Nat → Nat → Nat) (C t : Nat) : Nat :=
  md 3 (sumN (fun p => bk C p * x (S * C + p) t) S)

def Gu (bk : Nat → Nat → Nat) (L : List (Nat × Nat)) (C p : Nat) : Nat := GP (LibAccListFun.cfL L C) (bk C) (fun _ => 0) p
def Hu (bk : Nat → Nat → Nat) (L : List (Nat × Nat)) (C p : Nat) : Nat := HM (LibAccListFun.cfL L C) (bk C) (fun _ => 0) p

theorem pz (a w : Nat) : (a + 2 * 0) * w = a * w := by rw [Nat.mul_zero, Nat.add_zero]
theorem pz1 (a w : Nat) : (a + 0) * w = a * w := by rw [Nat.add_zero]

/-- **odd_unit.** -/
theorem odd_unit (k S : Nat) (x bk : Nat → Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * k + 1 → t < k → md 2 (sumN (fun p => bk C p * x (S * C + p) t) S) = 0)
    (hodd : ∀ C, C < 2 * k + 1 → md 2 (sumN (bk C) S) = 1) :
    ∃ pf qf : Nat → Nat, (∀ i, pf i + qf i ≤ 1) ∧
      (∀ t, t < k → md 6 (sumN (fun i => (pf i + 5 * qf i) * x i t) (S * (2 * k + 1))) = 0) ∧
      md 2 (sumN (fun i => pf i + qf i) (S * (2 * k + 1))) = 1 := by
  obtain ⟨L, hlen, hall, hdist, hrel⟩ := LibAccOddDep.odd_dep k (2 * k + 1) (U S x bk) (Nat.lt_succ_self _)
  have hs : ∀ C, LibAccListFun.cfL L C = 0 ∨ LibAccListFun.cfL L C = 1 ∨ LibAccListFun.cfL L C = 2 := fun C =>
    LibAccListFun.cf_le (fun z => z = 0 ∨ z = 1 ∨ z = 2) C (Or.inl rfl) L
      (LibAccOddDep.allL_mono (fun _ h => Or.inr h.2) L hall)
  have hlt : LibAccOddDep.AllL (fun y => y.1 < 2 * k + 1) L := LibAccOddDep.allL_mono (fun _ h => h.1) L hall
  have hrelC : ∀ t, t < k → md 3 (sumN (fun C => LibAccListFun.cfL L C * U S x bk C t) (2 * k + 1)) = 0 :=
    fun t ht => by rw [← LibAccListFun.sumL_eq (U S x bk) t (2 * k + 1) L hdist hlt]; exact hrel t ht
  have blk : ∀ f : Nat → Nat → Nat, sumN (fun i => f (dv S i) (md S i)) (S * (2 * k + 1)) =
      sumN (fun C => sumN (fun p => f C p) S) (2 * k + 1) := fun f => by
    rw [LibAccBlkSum.sum_blocks]
    exact sum_congr _ _ _ (fun C _ => sum_congr _ _ _ (fun p hp => by
      show f (dv S (S * C + p)) (md S (S * C + p)) = f C p
      rw [LibAccBlkSum.blk_dv _ _ _ hp, LibAccBlkSum.blk_md _ _ _ hp]))
  refine ⟨fun i => Gu bk L (dv S i) (md S i), fun i => Hu bk L (dv S i) (md S i), fun i => ?_, fun t ht => ?_, ?_⟩
  · exact gh_le _ _ _ _ (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (hb _ _))
  · have e := blk (fun C p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t)
    have e2 : sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x i t) (S * (2 * k + 1)) =
        sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x (S * dv S i + md S i) t) (S * (2 * k + 1)) :=
      sum_congr _ _ _ (fun i _ => by rw [← LibMod.spec S i])
    show md 6 (sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x i t) (S * (2 * k + 1))) = 0
    rw [e2, e]
    refine LibAccBlkSum.crt6 _ ?_ ?_
    · have m2 : ∀ C, C < 2 * k + 1 → md 2 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) = md 2 0 :=
        fun C hC => by
          refine (b2 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
          rw [sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz1 _ _), ← md_mul_r two_pos, h2 C t hC ht,
            Nat.mul_zero]
      rw [md_sum 2 two_pos _ (fun _ => 0) _ m2, zsum]; rfl
    · have m3 : ∀ C, C < 2 * k + 1 → md 3 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) =
          md 3 (LibAccListFun.cfL L C * U S x bk C t) := fun C _ => by
        refine (b3 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
        show _ = md 3 (LibAccListFun.cfL L C * md 3 (sumN (fun p => bk C p * x (S * C + p) t) S))
        rw [md_mul_r three_pos, sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz _ _)]
      rw [md_sum 3 three_pos _ _ _ m3]
      exact hrelC t ht
  · have e := blk (fun C p => Gu bk L C p + Hu bk L C p)
    show md 2 (sumN (fun i => Gu bk L (dv S i) (md S i) + Hu bk L (dv S i) (md S i)) (S * (2 * k + 1))) = 1
    rw [e]
    have m2 : ∀ C, C < 2 * k + 1 → md 2 (sumN (fun p => Gu bk L C p + Hu bk L C p) S) =
        md 2 (nz (LibAccListFun.cfL L C) * 1) := fun C hC => by
      have q := b2 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun _ => 1) S 1 rfl
      have ea : sumN (fun p => (GP (LibAccListFun.cfL L C) (bk C) (fun _ => 0) p + 1 * HM (LibAccListFun.cfL L C) (bk C) (fun _ => 0) p) * 1) S =
          sumN (fun p => Gu bk L C p + Hu bk L C p) S :=
        sum_congr _ _ _ (fun p _ => by rw [Nat.one_mul, Nat.mul_one]; rfl)
      have eb : sumN (fun p => (bk C p + 0) * 1) S = sumN (bk C) S :=
        sum_congr _ _ _ (fun p _ => by rw [Nat.add_zero, Nat.mul_one])
      rw [ea, eb, ← md_mul_r two_pos, hodd C hC] at q
      exact q
    rw [md_sum 2 two_pos _ _ _ m2,
      LibAccListFun.len_eq (2 * k + 1) L hdist (LibAccOddDep.allL_mono (fun y h => ⟨h.1, fun e => by
        cases h.2 with
        | inl h1 => rw [h1] at e; exact Nat.noConfusion e
        | inr h2 => rw [h2] at e; exact Nat.noConfusion e⟩) L hall)]
    exact hlen

end LibAccOddUnit

#print axioms LibAccOddUnit.pz
#print axioms LibAccOddUnit.pz1
#print axioms LibAccOddUnit.odd_unit
