/-
  lib/acc/AccFieldCost46.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F46: the savings bound for
  the counted table list itself. The count of satLC (AccFieldCost26) has three parts (the OR-rest build, the LF table
  build, the pruning cells); if each is at most 2^a and a + 2 ≤ n', the build cost is at most 2^n' and the savings bound
  holds with the polynomial P = 1 + Pc (sat_save_pow, AccFieldCost41):
      satCost n' k M f (satLC n' k M f).2 cc ≤ 2^n'·(2n' + 3 + 2(1 + Pc))                          (sat_save_LC)
  The LF part is bounded by lf_bits (AccFieldCost45).
    satLC_bits, sat_save_LC
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost45

namespace LibAccFieldCost46
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable
  LibAccFieldCost26 LibAccFieldCost41 LibAccFieldCost42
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

theorem satLC_bits (n' k M a : Nat) (f : AF)
    (h1 : 2 ^ k * (szA f + (k + 2) * lvA f) + 1 ≤ 2 ^ a)
    (h2 : (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).2 ≤ 2 ^ a)
    (h3 : cellsP (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).1 ≤ 2 ^ a) :
    (satLC n' k M f).2 ≤ 2 ^ (a + 2) := by
  rw [satLC_cnt]
  exact b_add (b_mono (b_add h1 h2) (Nat.le_refl _)) (b_mono h3 (Nat.le_succ a))

/-- **The savings bound for the counted table list.** -/
theorem sat_save_LC (n' k M d a : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (h1 : 2 ^ k * (szA f + (k + 2) * lvA f) + 1 ≤ 2 ^ a)
    (h2 : (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).2 ≤ 2 ^ a)
    (h3 : cellsP (LFC (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) 1 (satB n' k M f)
      (LmOf (psUp facF M).length (dpA (gOf n' k f)))
      (seedD (eOf (satB n' k M f)) (satB n' k M f)
        (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (gOf n' k f) (LmOf (psUp facF M).length (dpA (gOf n' k f)))))).1 ≤ 2 ^ a)
    (ha : a + 2 ≤ n') (cc Pc : Nat) (hcc : cc ≤ Pc) :
    satCost n' k M f (satLC n' k M f).2 cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * (1 + Pc)) :=
  sat_save_pow n' k M d f hM hmod hd hA _ cc Pc (b_mono (satLC_bits n' k M a f h1 h2 h3) ha) hcc

end LibAccFieldCost46

#print axioms LibAccFieldCost46.satLC_bits
#print axioms LibAccFieldCost46.sat_save_LC
