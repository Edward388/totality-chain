/-
  lib/acc/AccFieldCost41.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F41: the savings bound
  with a polynomial P. When the build cost is at most 2^n' (the condition s' ≤ 2^n' of the Williams scheme: the closed
  form of the counted table, AccFieldCost40, together with the other counted parts, has at most n' bits) and the call
  cost is cc ≤ Pc, sat_save holds with P = 1 + Pc:
      satCost n' k M f bc cc ≤ 2^n'·(2n' + 3 + 2(1 + Pc))                                        (sat_save_pow)
  and with the call cost of the stored SYM function (AccFieldCost17), Pc = |Gl| + 2 (sat_save_pow_call).
    sat_save_pow, sat_save_pow_call
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost40

namespace LibAccFieldCost41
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
  LibAccSatSave LibAccFieldCost17 LibAccFieldCost24

/-- **The savings bound with a polynomial P.** -/
theorem sat_save_pow (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (bc cc Pc : Nat) (hbc : bc ≤ 2 ^ n') (hcc : cc ≤ Pc) :
    satCost n' k M f bc cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * (1 + Pc)) :=
  (sat_save n' k M d f hM hmod hd hA bc cc (1 + Pc)
    (Nat.le_trans hbc (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_add_right 1 Pc))))
    (Nat.le_trans hcc (Nat.le_add_left Pc 1))).2

/-- **The same with the call cost of the stored SYM function.** -/
theorem sat_save_pow_call (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (bc : Nat) (hbc : bc ≤ 2 ^ n') (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat) (y : Int) :
    satCost n' k M f bc (callCost (msOf Gl Bd D N) y) ≤ 2 ^ n' * (2 * n' + 3 + 2 * (1 + (Gl.length + 2))) :=
  sat_save_pow n' k M d f hM hmod hd hA bc _ _ hbc (Nat.le_of_eq (call_le Gl Bd D N y))

end LibAccFieldCost41

#print axioms LibAccFieldCost41.sat_save_pow
#print axioms LibAccFieldCost41.sat_save_pow_call
