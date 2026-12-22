/-
  lib/acc/AccFieldCost61.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F61: the savings bound for
  the actual counted table with the OR-rest part and the pruning cells in closed form from the sat_save hypotheses:
  with Q' the quantity bounded by n' in sat_save (hA),
      k + depth (szA f + (k+2)·lvA f) + 1 ≤ a,   Q' + depth (Q' + 1) ≤ a,   (LFC …).2 ≤ 2^a,   a + 2 ≤ n'
  give satCost n' k M f (satLC n' k M f).2 cc ≤ 2^n'·(2n' + 3 + 2(1 + Pc)) for cc ≤ Pc          (sat_save_closed)
  The only remaining counted hypothesis is the LF build bound (LFC_closed, AccFieldCost57, with model_hyps,
  AccFieldCost60).
    sat_save_closed
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost60

namespace LibAccFieldCost61
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable
  LibAccFieldCost26 LibAccFieldCost41 LibAccFieldCost42 LibAccFieldCost46 LibAccFieldCost48 LibAccFieldCost59
  LibAccSatCostB19 LibAccFieldCost23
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccZetaTree LibAccSatTable LibAccTableCost LibAccSatD LibAccSatParam LibAccSatTotal LibAccSatCostT LibAccSatQP
  LibAccSatSave

/-- **The savings bound for the actual table, two parts closed.** -/
theorem sat_save_closed (n' k M d a : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) ≤ n')
    (h1 : k + depth (szA f + (k + 2) * lvA f) + 1 ≤ a)
    (h3 : ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + depth (((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + 1) ≤ a)
    (h2 : (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f) (LmOf (psUp facF M).length (dpA (gOf n' k f))) (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).2 ≤ 2 ^ a)
    (ha : a + 2 ≤ n') (cc Pc : Nat) (hcc : cc ≤ Pc) :
    satCost n' k M f (satLC n' k M f).2 cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * (1 + Pc)) :=
  sat_save_LC n' k M d a f hM hmod hd hA (b_mono (orRest_bits k _) h1) h2
    (Nat.le_trans (cells_sat n' k M d f hM hmod hd) (pow2_mono h3)) ha cc Pc hcc

end LibAccFieldCost61

#print axioms LibAccFieldCost61.sat_save_closed
