/-
  lib/acc/AccFieldCost58.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F58: the pruning cells of
  the AND list LM of acc_sym_modelD (AccSatD) under its hypotheses: rows have at most Q variables and there are fewer
  than 2^Q rows, Q = (cC M M ((M·M+1)(d+1))·depth B)^kKm((M·M+1)(d+1)), so
      cellsP (LM n M B f) ≤ 2^(Q + depth (Q + 1))                                                  (cells_LM)
  This is the closed-form third part of sat_save_LC for the table of any formula with M-bounded moduli.
    cells_LM
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost57

namespace LibAccFieldCost58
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
  LibAccSatD LibAccFieldCost42 LibAccFieldCost48 LibAccFieldCost55 LibAccSatCostB23

/-- **The pruning cells of the model AND list.** -/
theorem cells_LM (n M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hB : fanA f ≤ B) (hn : n + 1 ≤ B) (hMB : M * M ≤ B) (hsz : (M * M + 1) * (szA f + 1) ≤ 2 * B) :
    cellsP (LM n M B f) ≤ 2 ^ (((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) + depth (((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) + 1)) := by
  have hm := acc_sym_modelD n M d B f hM hmod hd hB hn hMB hsz
  have h1 := cellsP_le _ _ (rows_of_fan _ _ hm.2.1)
  rw [← LibAccSatTotal.lenL_eq] at h1
  exact Nat.le_trans h1 (b_mul (Nat.le_of_lt hm.2.2) (b_depth _))

end LibAccFieldCost58

#print axioms LibAccFieldCost58.cells_LM
