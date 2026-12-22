/-
  lib/acc/AccFieldCost76.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F76: the bit length β of
  the gate term of the actual table is bounded by an explicit expression in M, d and DB (quadratic in DB for fixed M, d):
      β ≤ (bM+1)·Tb + (b·pp(M+1,M)·M+1)·M + 4 + gWu' M Tb M + 2,   b = depth 4 + DB,
      Tb = 3·(depth (2(M·M+1)(d+3)) + depth 3 + DB)                                               (bnd_beta)
  from a_bits (AccFieldCost75), bnd_tF (AccFieldCost74), maxEF ≤ M (model_rest) and depth (2B+1) ≤ depth 4 + depth B.
    pp_add, pp_mono, satB_pos, depth_2B1, abits_mono, bnd_beta
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost75

namespace LibAccFieldCost76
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

theorem pp_add (p j : Nat) (hp : 1 ≤ p) : ∀ m, pp p j ≤ pp p (j + m)
  | 0 => Nat.le_refl _
  | m + 1 => Nat.le_trans (pp_add p j hp m) (show pp p (j + m) ≤ p * pp p (j + m) from Nat.le_mul_of_pos_left _ hp)

theorem pp_mono {p j j' : Nat} (hp : 1 ≤ p) (h : j ≤ j') : pp p j ≤ pp p j' := by
  obtain ⟨m, hm⟩ := Nat.le.dest h
  rw [← hm]
  exact pp_add p j hp m

theorem satB_pos (n' k M : Nat) (f : AF) : 1 ≤ satB n' k M f := by
  unfold satB
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.two_pow_pos k)) (Nat.le_add_left 1 _)

theorem depth_2B1 (n' k M : Nat) (f : AF) : depth (2 * satB n' k M f + 1) ≤ (depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) := by
  have h1 := satB_pos n' k M f
  refine Nat.le_trans (LibAccFieldCost38.depth_mono (?_ : _ ≤ 4 * satB n' k M f))
    (Nat.le_trans (LibAccClosedBound.depth_mul _ _) (Nat.add_le_add_left (bnd_B n' k M f) _))
  generalize satB n' k M f = B at h1
  obtain ⟨c, hc⟩ := Nat.le.dest h1
  rw [← hc]
  exact Nat.le_trans (Nat.le_add_right (2 * (1 + c) + 1) (1 + 2 * c)) (Nat.le_of_eq (by lib_nat))

theorem abits_mono {K b T E b' T' E' : Nat} (hb : b ≤ b') (hT : T ≤ T') (hE : E ≤ E') :
    (b * K + 1) * T + (b * pp (K + 1) E * K + 1) * E + 4 + gWu' K T E + 2 ≤
      (b' * K + 1) * T' + (b' * pp (K + 1) E' * K + 1) * E' + 4 + gWu' K T' E' + 2 := by
  have hp : pp (K + 1) E ≤ pp (K + 1) E' := pp_mono (Nat.le_add_left 1 K) hE
  unfold gWu'
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right K hb) 1) hT)
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right K (Nat.mul_le_mul hb hp)) 1) hE)) 4)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right K hT)
      (Nat.mul_le_mul hE (Nat.mul_le_mul_left K hp))) 1)) 2

theorem bnd_beta (n' k M d : Nat) (f : AF) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    depth ((gAu' M (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (maxEF facF (wrapA (tr n' (orRest k f)))) * 2 ^ gWu' M (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (maxEF facF (wrapA (tr n' (orRest k f))))) + 1) ≤ ((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * M + 1) * (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) + ((depth 4 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) * pp (M + 1) M * M + 1) * M + 4 + gWu' M (3 * (depth (2 * ((M * M + 1) * (d + 3))) + (depth 3 + (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))))) M + 2 := by
  refine Nat.le_trans (a_bits _ _ _ _) (abits_mono (depth_2B1 n' k M f)
    (bnd_tF n' k M d f hmod hd) ?_)
  obtain ⟨hm1, _, _, _⟩ := orRest_shape k f M hmod
  exact maxEF_wrap facF M _ (maxEF_le facF M (fun m => 1 ≤ m ∧ m ≤ M) (fun m h => facMaxE_le facF M (facF_ok M) m h.1 h.2) _
    (mods_tr n' M _ hm1))

end LibAccFieldCost76

#print axioms LibAccFieldCost76.pp_add
#print axioms LibAccFieldCost76.pp_mono
#print axioms LibAccFieldCost76.satB_pos
#print axioms LibAccFieldCost76.depth_2B1
#print axioms LibAccFieldCost76.abits_mono
#print axioms LibAccFieldCost76.bnd_beta
