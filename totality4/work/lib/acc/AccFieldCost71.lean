/-
  lib/acc/AccFieldCost71.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F71: three of the piece
  bounds of sat_save_Hb (AccFieldCost70) for the actual table, in terms of Q' (the quantity bounded by n' in sat_save):
      bit length of the norm Nn ≤ Q'                                   (bnd_m, from sat_N)
      bit length of prodN + lenS ≤ Q' + 1                              (bnd_s, from sat_S and prodN = lenS)
      3^J ≤ (2·(depth 2 + Q') + 1)^2                                   (bnd_T, three_J with nF = Nn)
    two_lt, bnd_m, bnd_s, bnd_T
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost70

namespace LibAccFieldCost71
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

theorem two_lt (Vs : List (List (List (List Nat)))) (Z : Nat) (h : lenS (prodL' Vs) < 2 ^ Z) :
    prodN Vs + lenS (prodL' Vs) < 2 ^ (Z + 1) := by
  have hc : lenS (prodL' Vs) = prodN Vs := by rw [lenS_cntL, len_prod]
  rw [hc] at h ⊢
  show _ < 2 ^ Z * 2
  have e2 : 2 ^ Z * 2 = 2 ^ Z + 2 ^ Z := by generalize 2 ^ Z = y; lib_nat
  rw [e2]
  exact Nat.add_lt_add h h

theorem bnd_m (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    depth ((DNfun2 (layT (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)) []) (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) 1
      (LibAccTopOne.lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)))))).2) ≤ ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) := by
  have h := sat_N n' k M d f hM hmod hd
  have e : gOf n' k f = wrapA (tr n' (orRest k f)) := by unfold gOf; rw [orRestC_val]
  rw [e] at h
  exact h

theorem bnd_s (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    depth (prodN (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) + LibAccTopOne.lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))))) ≤ ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1))) + 1 := by
  have h := sat_S n' k M d f hM hmod hd
  have e : gOf n' k f = wrapA (tr n' (orRest k f)) := by unfold gOf; rw [orRestC_val]
  rw [e] at h
  unfold PF at h
  exact depth_le_of _ _ (two_lt _ _ h)

theorem bnd_T (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    3 ^ (depth2 (nF (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)) (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))))))) ≤ (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) := by
  apply three_J
  rw [nF_eq _ []]
  exact bnd_m n' k M d f hM hmod hd

end LibAccFieldCost71

#print axioms LibAccFieldCost71.two_lt
#print axioms LibAccFieldCost71.bnd_m
#print axioms LibAccFieldCost71.bnd_s
#print axioms LibAccFieldCost71.bnd_T
