/-
  lib/acc/AccFieldCost81.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F81: the savings bound for
  the actual counted table with every bit length replaced by its explicit bound (AccFieldCost71–AccFieldCost80):
      satCost n' k M f (satLC …).2 cc ≤ 2^n' · (2n' + 3 + 2(1 + Pc))
  under hA (Q' ≤ n'), h1, h3, a + 2 ≤ n' and one explicit inequality HbQ ≤ a, where HbQ = Hb at the bounds
  (V = depth((M²+1)(d+3)+1), S = Q'+1, Lb = depth((M²+1)(d+3)), G = depth 3 + DB, C, X, W, Qq, Mm = Q', β_b, γ, T = Ts,
  L = (M²+1)(d+3)); every argument of HbQ is a polynomial in Q', DB and constants of M, d.
    sat_save_Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost80

namespace LibAccFieldCost81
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
  LibAccSymClosedP LibAccMixedSem
  LibAccSymClosedM LibAccSatCostB1 LibAccSatCostB20 LibAccFieldCost37 LibAccFieldCost56 LibAccFieldCost47
  LibAccSymClosedMD LibAccSatCostB19 LibAccFieldCost35 LibAccFieldCost36 LibAccFieldCost33 LibAccFieldCost30
  LibAccSatCostB23 LibAccSatCostB11 LibAccSatCostB12 LibAccSatCostB14 LibAccSatCostB18 LibAccFieldCost57 LibAccFieldCost60
  LibAccSatD LibAccSeedD LibAccFactor LibAccModelTr LibAccFactorD LibAccSymModel LibAccFieldCost62 LibAccFieldCost61
  LibAccFieldCost26 LibAccFieldCost42 LibAccFieldCost23 LibAccSatParam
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
open Found.Pnp815 LibAccSatD LibAccSymClosedMD LibAccSatCostB19 LibAccSatCostB23 LibAccModelTr LibAccFactorD
  LibAccPrimeList LibAccSeedD LibAccRestrict LibAccFactor LibAccSatTable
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
  LibAccFieldCost63 LibAccFieldCost38 LibAccAmpDepth
  LibAccFieldCost65 LibAccFieldCost69
  LibAccFieldCost68 LibAccFieldCost64 LibAccFieldCost38 LibAccProdBad LibAccMixedField LibAccSatCostB1
  LibAccFieldCost66 LibAccFieldCost71 LibAccToLCGL
  LibAccFieldCost60 LibAccFieldCost72 LibAccSymClosedP
  LibAccFieldCost73 LibAccSymClosedMD
  LibAccFieldCost74 LibAccFieldCost75 LibAccFieldCost36 LibAccLucasB
  LibAccFieldCost76 LibAccFieldCost71
  LibAccFieldCost77 LibAccFieldCost43 LibAccFieldCost33 LibAccFieldCost30
  LibAccFieldCost78 LibAccMixedSize LibAccSatCostB18 LibAccSumFold LibAccFold2 LibAccDepth2 LibAccAmpDepth
  LibAccFieldCost79 LibAccMixedBX LibAccShortGL LibAccSymClosedM LibAccToLCGL
  LibAccFieldCost80 LibAccFieldCost70 LibAccFieldCost69 LibAccFieldCost72 LibAccFieldCost73 LibAccFieldCost77

/-- **The savings bound, every bit length replaced by its explicit bound.** -/
theorem sat_save_Q (n' k M d a : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) ≤ n')
    (h1 : k + depth (szA f + (k + 2) * lvA f) + 1 ≤ a)
    (h3 : ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + depth (((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + 1) ≤ a)
    (hHb : Hb (depth (((M * M + 1) * (d + 3)) + 1)) (((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + 1) (depth ((M * M + 1) * (d + 3))) (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) (depth ((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) + 3 * ((((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * M + 1) * (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) + ((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * pp (M + 1) M * M + 1) * M + 4 + gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M + 2) * ((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1))) + depth (3 * (((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M)) + 7) + 1) (depth ((((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) + 1) ^ ((M * M + 1) * (d + 3)))) (depth (((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) + 2)) (depth (M + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) + 1) ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) (((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * M + 1) * (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) + ((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * pp (M + 1) M * M + 1) * M + 4 + gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M + 2) (depth (((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) + 1)) ((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) ((M * M + 1) * (d + 3)) ≤ a)
    (ha : a + 2 ≤ n') (cc Pc : Nat) (hcc : cc ≤ Pc) :
    satCost n' k M f (satLC n' k M f).2 cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * (1 + Pc)) :=
  sat_save_Hb n' k M d a f hM hmod hd hA h1 h3 _ _ _ _ _ _ _ _ _ _ _ _ _
    (bnd_v n' k M d f hmod hd) (bnd_s n' k M d f hM hmod hd) (bnd_l n' k M d f hmod hd) (bnd_g n' k M d f hmod hd)
    (bnd_c n' k M d f hM hmod hd) (bnd_x n' k M d f hM hmod hd) (bnd_w n' k M d f hM hmod hd)
    (bnd_q n' k M d f hM hmod hd) (bnd_m n' k M d f hM hmod hd) (bnd_beta n' k M d f hmod hd)
    (bnd_gamma n' k M d f hM hmod hd) (bnd_T n' k M d f hM hmod hd) (bnd_L n' k M d f hmod hd) hHb ha cc Pc hcc

end LibAccFieldCost81

#print axioms LibAccFieldCost81.sat_save_Q
