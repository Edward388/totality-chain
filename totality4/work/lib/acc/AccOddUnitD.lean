/-
  lib/acc/AccOddUnitD.lean — T46 shared library, P vs NP cell 5' (round 1321, units that track a fixed mod-2 pattern).
  odd_unitD: as AccOddUnit.odd_unit, but the block of window C has sum delta t mod 2 in coordinate t (the same pattern
  delta for every window) instead of 0. Then the disjoint +1 and -1 sets (pf, qf) have signed sum 3 delta t mod 6 in
  every coordinate t (mod-3 neutral; the mod-2 part is delta t because an odd number of blocks is used) and odd total
  size. These are the units of AccParCirc.par_circ. crt6g: Chinese remainders for equal residues.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOddUnit
namespace LibAccOddUnitD
open LibMod (md dv md_lt md_mul_r)
open LibAccCoverB (sumN)
open LibAccTernPar (sum_congr nz)
open LibAccJointZS (GP HM b2 b3 gh_le md_sum zsum two_pos three_pos)
open LibAccOddUnit (U Gu Hu pz pz1)

theorem six_pos : 0 < 6 := Nat.succ_pos 5

theorem crt6g (x y : Nat) (h2 : md 2 x = md 2 y) (h3 : md 3 x = md 3 y) : md 6 x = md 6 y := by
  have a2 : md 2 (x + 5 * y) = 0 := by
    rw [← LibMod.md_add_l two_pos, h2, LibMod.md_add_l two_pos, show y + 5 * y = 0 + 2 * (3 * y) by lib_nat,
      LibMod.md_add_mul two_pos]; rfl
  have a3 : md 3 (x + 5 * y) = 0 := by
    rw [← LibMod.md_add_l three_pos, h3, LibMod.md_add_l three_pos, show y + 5 * y = 0 + 3 * (2 * y) by lib_nat,
      LibMod.md_add_mul three_pos]; rfl
  have z := LibAccBlkSum.crt6 _ a2 a3
  have e : md 6 x = md 6 (x + 5 * y + y) := by
    rw [show x + 5 * y + y = x + 6 * y by lib_nat, LibMod.md_add_mul six_pos]
  rw [e, ← LibMod.md_add_l six_pos, z]
  show md 6 (md 6 0 + y) = md 6 y
  rw [LibMod.md_add_l six_pos, Nat.zero_add]

theorem sum_mulR (a : Nat → Nat) (D : Nat) : ∀ M : Nat, sumN (fun C => a C * D) M = sumN a M * D
  | 0 => (Nat.zero_mul D).symm
  | M + 1 => by
    show sumN (fun C => a C * D) M + a M * D = (sumN a M + a M) * D
    rw [sum_mulR a D M]
    generalize sumN a M = s
    generalize a M = b
    lib_nat

theorem odd_mul (l D : Nat) (h : md 2 l = 1) : md 2 (l * D) = md 2 D := by
  have s := LibMod.spec 2 l
  rw [h] at s
  rw [s]
  generalize dv 2 l = q
  rw [show (2 * q + 1) * D = D + 2 * (q * D) by lib_nat, LibMod.md_add_mul two_pos]

/-- **odd_unitD.** -/
theorem odd_unitD (k S : Nat) (x bk : Nat → Nat → Nat) (delta : Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * k + 1 → t < k → md 2 (sumN (fun p => bk C p * x (S * C + p) t) S) = md 2 (delta t))
    (hodd : ∀ C, C < 2 * k + 1 → md 2 (sumN (bk C) S) = 1) :
    ∃ pf qf : Nat → Nat, (∀ i, pf i + qf i ≤ 1) ∧
      (∀ t, t < k → md 6 (sumN (fun i => (pf i + 5 * qf i) * x i t) (S * (2 * k + 1))) = md 6 (3 * delta t)) ∧
      md 2 (sumN (fun i => pf i + qf i) (S * (2 * k + 1))) = 1 := by
  obtain ⟨L, hlen, hall, hdist, hrel⟩ := LibAccOddDep.odd_dep k (2 * k + 1) (U S x bk) (Nat.lt_succ_self _)
  have hs : ∀ C, LibAccListFun.cfL L C = 0 ∨ LibAccListFun.cfL L C = 1 ∨ LibAccListFun.cfL L C = 2 := fun C =>
    LibAccListFun.cf_le (fun z => z = 0 ∨ z = 1 ∨ z = 2) C (Or.inl rfl) L
      (LibAccOddDep.allL_mono (fun _ h => Or.inr h.2) L hall)
  have hlt : LibAccOddDep.AllL (fun y => y.1 < 2 * k + 1) L := LibAccOddDep.allL_mono (fun _ h => h.1) L hall
  have hrelC : ∀ t, t < k → md 3 (sumN (fun C => LibAccListFun.cfL L C * U S x bk C t) (2 * k + 1)) = 0 :=
    fun t ht => by rw [← LibAccListFun.sumL_eq (U S x bk) t (2 * k + 1) L hdist hlt]; exact hrel t ht
  have hlenE : sumN (fun C => nz (LibAccListFun.cfL L C) * 1) (2 * k + 1) = L.length :=
    LibAccListFun.len_eq (2 * k + 1) L hdist (LibAccOddDep.allL_mono (fun y h => ⟨h.1, fun e => by
        cases h.2 with
        | inl h1 => rw [h1] at e; exact Nat.noConfusion e
        | inr h2 => rw [h2] at e; exact Nat.noConfusion e⟩) L hall)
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
    show md 6 (sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x i t) (S * (2 * k + 1))) = _
    rw [e2, e]
    refine crt6g _ _ ?_ ?_
    · have m2 : ∀ C, C < 2 * k + 1 → md 2 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) =
          md 2 (nz (LibAccListFun.cfL L C) * 1 * delta t) := fun C hC => by
          refine (b2 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
          rw [sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz1 _ _), ← md_mul_r two_pos, h2 C t hC ht,
            md_mul_r two_pos, Nat.mul_one]
      rw [md_sum 2 two_pos _ _ _ m2, sum_mulR, hlenE, odd_mul _ _ hlen,
        show 3 * delta t = delta t + 2 * delta t by lib_nat, LibMod.md_add_mul two_pos]
    · have m3 : ∀ C, C < 2 * k + 1 → md 3 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) =
          md 3 (LibAccListFun.cfL L C * U S x bk C t) := fun C _ => by
        refine (b3 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
        show _ = md 3 (LibAccListFun.cfL L C * md 3 (sumN (fun p => bk C p * x (S * C + p) t) S))
        rw [md_mul_r three_pos, sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz _ _)]
      rw [md_sum 3 three_pos _ _ _ m3, hrelC t ht, show 3 * delta t = 0 + 3 * delta t by lib_nat, LibMod.md_add_mul three_pos]
      rfl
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
    rw [md_sum 2 two_pos _ _ _ m2, hlenE]
    exact hlen

end LibAccOddUnitD

#print axioms LibAccOddUnitD.six_pos
#print axioms LibAccOddUnitD.crt6g
#print axioms LibAccOddUnitD.sum_mulR
#print axioms LibAccOddUnitD.odd_mul
#print axioms LibAccOddUnitD.odd_unitD
