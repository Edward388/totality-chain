/-
  lib/acc/AccFieldCost77.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F77: the bit lengths γ, w
  and x of the actual table (the exponent pieces of the dominant term β·3^J·2^(γL)) are bounded through
      3^J·W + 1 ≤ Ts·Wb + 1,   Ts = (2(depth 2 + Q') + 1)^2,   Wb = gWu' M Tb M                       (core_le)
  (bnd_T, bnd_tF, maxEF ≤ M):  γ ≤ depth (Ts·Wb + 1), w ≤ depth (Ts·Wb + 2), x ≤ depth ((Ts·Wb + 1)^((M·M+1)(d+3))).
    pw_add, pw_exp, gW_mono, gW_le, core_le, bnd_gamma, bnd_w, bnd_x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost76

namespace LibAccFieldCost77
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

theorem pw_add (y a : Nat) (hy : 1 ≤ y) : ∀ m, y ^ a ≤ y ^ (a + m)
  | 0 => Nat.le_refl _
  | m + 1 => Nat.le_trans (pw_add y a hy m) (Nat.le_mul_of_pos_right _ hy)

theorem pw_exp {y a b : Nat} (hy : 1 ≤ y) (h : a ≤ b) : y ^ a ≤ y ^ b := by
  obtain ⟨m, hm⟩ := Nat.le.dest h
  rw [← hm]
  exact pw_add y a hy m

theorem gW_mono {K T E T' E' : Nat} (hT : T ≤ T') (hE : E ≤ E') : gWu' K T E ≤ gWu' K T' E' := by
  unfold gWu'
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right K hT)
    (Nat.mul_le_mul hE (Nat.mul_le_mul_left K (pp_mono (Nat.le_add_left 1 K) hE)))) 1

theorem gW_le (n' k M d : Nat) (f : AF) (hmod : ModLe M f) (hd : dpA f ≤ d) : (gWu' M (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (maxEF facF (wrapA (tr n' (orRest k f))))) ≤ (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) := by
  refine gW_mono (bnd_tF n' k M d f hmod hd) ?_
  obtain ⟨hm1, _, _, _⟩ := orRest_shape k f M hmod
  exact maxEF_wrap facF M _ (maxEF_le facF M (fun m => 1 ≤ m ∧ m ≤ M) (fun m h => facMaxE_le facF M (facF_ok M) m h.1 h.2) _
    (mods_tr n' M _ hm1))

theorem core_le (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    3 ^ (depth2 (nF (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)) (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))))))) * (gWu' M (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (maxEF facF (wrapA (tr n' (orRest k f))))) ≤ ((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) :=
  Nat.mul_le_mul (bnd_T n' k M d f hM hmod hd) (gW_le n' k M d f hmod hd)

theorem bnd_gamma (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    depth (3 ^ (depth2 (nF (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)) (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))))))) * (gWu' M (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (maxEF facF (wrapA (tr n' (orRest k f))))) + 1) ≤ depth (((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) + 1) :=
  LibAccFieldCost38.depth_mono (Nat.add_le_add_right (core_le n' k M d f hM hmod hd) 1)

theorem bnd_w (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    depth (3 ^ (depth2 (nF (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)) (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))))))) * (gWu' M (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (maxEF facF (wrapA (tr n' (orRest k f))))) + 2) ≤ depth (((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) + 2) :=
  LibAccFieldCost38.depth_mono (Nat.add_le_add_right (core_le n' k M d f hM hmod hd) 2)

theorem bnd_x (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    depth ((3 ^ (depth2 (nF (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)) (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) 1 (LibAccTopOne.lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))))))) * (gWu' M (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (maxEF facF (wrapA (tr n' (orRest k f))))) + 1) ^ (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)).length) ≤ depth ((((2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1)) * (gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M) + 1) ^ ((M * M + 1) * (d + 3))) := by
  refine LibAccFieldCost38.depth_mono (Nat.le_trans (LibAccFieldCost2.pow_base' (Nat.add_le_add_right
    (core_le n' k M d f hM hmod hd) 1) _) ?_)
  exact pw_exp (Nat.le_add_left 1 _) (bnd_L n' k M d f hmod hd)

end LibAccFieldCost77

#print axioms LibAccFieldCost77.pw_add
#print axioms LibAccFieldCost77.pw_exp
#print axioms LibAccFieldCost77.gW_mono
#print axioms LibAccFieldCost77.gW_le
#print axioms LibAccFieldCost77.core_le
#print axioms LibAccFieldCost77.bnd_gamma
#print axioms LibAccFieldCost77.bnd_w
#print axioms LibAccFieldCost77.bnd_x
