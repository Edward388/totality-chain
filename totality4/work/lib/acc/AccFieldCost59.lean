/-
  lib/acc/AccFieldCost59.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F59: the pruning cells of
  the actual counted table of satLC (AccFieldCost26) from the hypotheses of sat_save only (2 ≤ M, ModLe M f, dpA f ≤ d):
      cellsP (LFC … (gOf n' k f) … (satB n' k M f) …).1 ≤ 2^(Q' + depth (Q' + 1)),
      Q' = (cC M M ((M·M+1)(d+3)) · (depth (M·M+1) + (k+1) + depth (szA f + lvA f + fanA f + n' + 2)))^kKm(…)   (cells_sat)
  Q' is exactly the quantity bounded by n' in sat_save; the B conditions are derived as in sat_dec (AccSatD) and the
  bound comes from cells_LM (AccFieldCost58). This is the third part h3 of sat_save_LC (AccFieldCost46).
    cells_sat
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost58

namespace LibAccFieldCost59
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField
  LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer
  LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam
  LibAccSatD LibAccFieldCost42 LibAccFieldCost48 LibAccFieldCost55 LibAccFieldCost58 LibAccSatCostB23
  LibAccFieldCost26 LibAccSatCostB19 LibAccFieldCost23
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable

/-- **The pruning cells of the actual table from the sat_save hypotheses.** -/
theorem cells_sat (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    cellsP (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f) (LmOf (psUp facF M).length (dpA (gOf n' k f))) (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).1 ≤ 2 ^ (((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + depth (((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + 1)) := by
  have e : gOf n' k f = wrapA (tr n' (orRest k f)) := by unfold gOf; rw [orRestC_val]
  rw [LFC_val, e]
  show cellsP (LM n' M (satB n' k M f) (orRest k f)) ≤ _
  unfold satB
  generalize hS : szA f + lvA f + fanA f + n' + 2 = S
  have hS1 : 1 ≤ S := by rw [← hS]; exact Nat.le_add_left 1 _
  have hM1 : 1 ≤ M * M + 1 := Nat.le_add_left 1 _
  have hP := one_le_two_pow k
  have hB1 : S ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul S).symm) (Nat.mul_le_mul_right S (Nat.mul_le_mul hM1 hP))
  have hfan : fanA f ≤ (M * M + 1) * 2 ^ k * S := by
    refine Nat.le_trans ?_ hB1; rw [← hS]
    exact Nat.le_trans (Nat.le_add_left _ (szA f + lvA f)) (Nat.le_trans (Nat.le_add_right _ n') (Nat.le_add_right _ 2))
  have h2k : 2 ^ k ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hM1))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hS1))
  have hn : n' + 1 ≤ (M * M + 1) * 2 ^ k * S := by
    refine Nat.le_trans ?_ hB1; rw [← hS]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left n' _) 1) (Nat.add_le_add_left (by decide : 1 ≤ 2) _)
  have hMB : M * M ≤ (M * M + 1) * 2 ^ k * S :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hP))
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hS1)))
  have hsz : (M * M + 1) * (2 ^ k * (szA f + lvA f) + 2) ≤ 2 * ((M * M + 1) * 2 ^ k * S) := by
    have e1 : 2 ^ k * (szA f + lvA f) + 2 ≤ 2 * (2 ^ k * S) := by
      rw [← hS]
      generalize 2 ^ k = q at hP
      generalize szA f + lvA f = a
      have : q * a + 2 ≤ q * a + q * 2 := Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul 2).symm) (Nat.mul_le_mul_right 2 hP)) _
      refine Nat.le_trans this ?_
      have e2 : q * a + q * 2 ≤ q * (a + fanA f + n' + 2) := by
        refine Nat.le_trans (Nat.le_of_eq (by lib_nat : q * a + q * 2 = q * (a + 2))) (Nat.mul_le_mul_left q ?_)
        exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right a (fanA f)) (Nat.le_add_right _ n')) 2
      refine Nat.le_trans e2 ?_
      generalize q * (a + fanA f + n' + 2) = y
      exact Nat.le_trans (Nat.le_add_left y y) (Nat.le_of_eq (by lib_nat))
    exact Nat.le_trans (Nat.mul_le_mul_left _ e1) (Nat.le_of_eq (by lib_nat))
  obtain ⟨hm1, hs1, hd1, hf1⟩ := orRest_shape k f M hmod
  have hsz' : (M * M + 1) * (szA (orRest k f) + 1) ≤ 2 * ((M * M + 1) * 2 ^ k * S) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs1)) hsz
  have hc := cells_LM n' M (d + 2) ((M * M + 1) * 2 ^ k * S) (orRest k f) hM hm1
    (Nat.le_trans hd1 (Nat.add_le_add_right hd 2)) (Nat.le_trans hf1 (max_le' h2k hfan)) hn hMB hsz'
  have hdB : depth ((M * M + 1) * 2 ^ k * S) ≤ depth (M * M + 1) + (k + 1) + depth S :=
    Nat.le_trans (LibAccClosedBound.depth_mul _ _)
      (Nat.add_le_add_right (Nat.le_trans (LibAccClosedBound.depth_mul _ _) (Nat.add_le_add_left (depth_two_pow k) _)) _)
  have hQ := LibAccFqLayer.pow_le (Nat.mul_le_mul_left (cC M M ((M * M + 1) * (d + 2 + 1))) hdB) (kKm ((M * M + 1) * (d + 2 + 1)))
  exact Nat.le_trans hc (pow2_mono (Nat.add_le_add hQ (LibAccFieldCost38.depth_mono (Nat.succ_le_succ hQ))))

end LibAccFieldCost59

#print axioms LibAccFieldCost59.cells_sat
