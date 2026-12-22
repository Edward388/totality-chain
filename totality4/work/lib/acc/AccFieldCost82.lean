/-
  lib/acc/AccFieldCost82.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F82: the only exponential
  piece of the bit-length expression, 2^(γ·L) with γ = depth Y, is at most (2Y + 1)^L (depth_le of AccAmpDepth), so
  the remaining hypothesis of sat_save_Q (AccFieldCost81) becomes a polynomial inequality HbP ≤ a:
      HbP v s l g c x w q m β Y T L = Hb with β·T·2^(γL) replaced by β·T·(2Y+1)^L                       (HbP, Hb_le_HbP)
      sat_save_P: satCost … ≤ 2^n'·(2n'+3+2(1+Pc)) under hA, h1, h3, a + 2 ≤ n' and HbP(bounds) ≤ a.
  With Y = Ts·Wb + 1 and L = (M²+1)(d+3), every argument of HbP is a polynomial in Q' and DB for fixed M, d.
    pow_depth_L, HbP, Hb_le_HbP, sat_save_P
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost81

namespace LibAccFieldCost82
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
  LibAccFieldCost81

theorem pow_depth_L (Y L : Nat) : 2 ^ (depth Y * L) ≤ (2 * Y + 1) ^ L := by
  rw [← LibAccFieldCost42.pow_mul2]
  exact LibAccFieldCost2.pow_base' (depth_le Y) L

/-- the bit-length expression with the exponential piece replaced by a power. -/
def HbP (v s l g c x w q m β Y T L : Nat) : Nat :=
  (1 + v + s) + (s + l + g + c + β * T * (2 * Y + 1) ^ L + x + w + 3) + (s + β * T * (2 * Y + 1) ^ L) + (q + 3 + s + m) + 3

theorem Hb_le_HbP (v s l g c x w q m β Y T L : Nat) :
    Hb v s l g c x w q m β (depth Y) T L ≤ HbP v s l g c x w q m β Y T L := by
  unfold Hb HbP
  have hP : β * T * 2 ^ (depth Y * L) ≤ β * T * (2 * Y + 1) ^ L := Nat.mul_le_mul_left _ (pow_depth_L Y L)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hP _) _) _) 3) _)
    (Nat.add_le_add_left hP s)) (Nat.le_refl _)) 3

/-- **The savings bound under one polynomial inequality.** -/
theorem sat_save_P (n' k M d a : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) ≤ n')
    (h1 : k + depth (szA f + (k + 2) * lvA f) + 1 ≤ a)
    (h3 : ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + depth (((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + 1) ≤ a)
    (hHb : HbP (depth (((M * M + 1) * (d + 3)) + 1)) (((cC M M ((M * M + 1) * (d + 2 + 1)) *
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
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) (((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * M + 1) * (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) + ((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * pp (M + 1) M * M + 1) * M + 4 + gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M + 2) (((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) + 1) ((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) ((M * M + 1) * (d + 3)) ≤ a)
    (ha : a + 2 ≤ n') (cc Pc : Nat) (hcc : cc ≤ Pc) :
    satCost n' k M f (satLC n' k M f).2 cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * (1 + Pc)) :=
  sat_save_Q n' k M d a f hM hmod hd hA h1 h3 (Nat.le_trans (Hb_le_HbP _ _ _ _ _ _ _ _ _ _ _ _ _) hHb) ha cc Pc hcc

end LibAccFieldCost82

#print axioms LibAccFieldCost82.pow_depth_L
#print axioms LibAccFieldCost82.Hb_le_HbP
#print axioms LibAccFieldCost82.sat_save_P
