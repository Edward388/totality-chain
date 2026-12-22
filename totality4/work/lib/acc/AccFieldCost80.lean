/-
  lib/acc/AccFieldCost80.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F80: the bit length q'
  of the top modulus of the actual table is linear in Q':
      q' ≤ depth (M + 1) · (2·(depth 2 + Q') + 1) + 1                                              (bnd_q)
  from q_bits (AccFieldCost79) with P = M + 1 (allKle_glOf, kAt_le: every layer prime is at most M), b1_glOf, the
  seed conditions of the table (sat_seeds, from model_hyps) and bnd_m (AccFieldCost71).
    dn_len_mono, len_layT, sat_ps, sat_seeds, bnd_q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost79

namespace LibAccFieldCost80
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

theorem dn_len_mono : ∀ (T T' : List Lay) (Bd : List (Nat × Nat)) (D N : Nat), B1 Bd → 1 ≤ N →
    T.length ≤ T'.length → (DNfun2 T Bd D N).2 ≤ (DNfun2 T' Bd D N).2
  | [], T', Bd, D, N, hB, hN, _ => nN_mono T' Bd D N hB hN
  | _ :: _, [], _, _, _, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: T, _ :: T', Bd, D, N, hB, hN, h => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D := LibAccClosedArith.one_le_pow (one_le_aN _ _ (hdB_two Bd hB)) D
    exact dn_len_mono T T' (tlB Bd) _ _ (tlB_B1 Bd hB) (Nat.le_trans hN (le_mul_r N _ h1)) (Nat.le_of_succ_le_succ h)

theorem len_layT : ∀ (Gl : GL) (σ : List (List (List Nat))), (layT Gl σ).length = Gl.length
  | [], _ => rfl
  | (_, _, _, _) :: Gl, _ => congrArg (· + 1) (len_layT Gl _)

theorem sat_ps (n' k M d : Nat) (f : AF) (hmod : ModLe M f) :
    1 ≤ satB n' k M f ∧ ∀ i, i < (psUp facF M).length → nthD (psUp facF M) i ≤ M := by
  obtain ⟨hm1, hs1, hd1, hf1⟩ := orRest_shape k f M hmod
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

  have hsz' : (M * M + 1) * (szA (orRest k f) + 1) ≤ 2 * ((M * M + 1) * 2 ^ k * S) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs1)) hsz
  have hdB : depth ((M * M + 1) * 2 ^ k * S) ≤ depth (M * M + 1) + (k + 1) + depth S :=
    Nat.le_trans (LibAccClosedBound.depth_mul _ _)
      (Nat.add_le_add_right (Nat.le_trans (LibAccClosedBound.depth_mul _ _) (Nat.add_le_add_left (depth_two_pow k) _)) _)
  have hQ := LibAccFqLayer.pow_le (Nat.mul_le_mul_left (cC M M ((M * M + 1) * (d + 2 + 1))) hdB) (kKm ((M * M + 1) * (d + 2 + 1)))
  have hB1 : 1 ≤ (M * M + 1) * 2 ^ k * S := Nat.le_trans (Nat.le_add_left 1 n') hn
  obtain ⟨_, _, _, hKp, _, _, hFs⟩ := model_hyps n' M _ (orRest k f) hm1 (Nat.le_trans hf1 (max_le' h2k hfan)) hB1 hMB
  exact ⟨hB1, hKp⟩

theorem sat_seeds (n' k M d : Nat) (f : AF) (hmod : ModLe M f) :
    1 ≤ satB n' k M f ∧ ∀ q, MemN q (1 :: qsUp (psUp facF M) (psUp facF M).length) → SeedOK (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))
      (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) q) q := by
  obtain ⟨hm1, hs1, hd1, hf1⟩ := orRest_shape k f M hmod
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

  have hsz' : (M * M + 1) * (szA (orRest k f) + 1) ≤ 2 * ((M * M + 1) * 2 ^ k * S) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs1)) hsz
  have hdB : depth ((M * M + 1) * 2 ^ k * S) ≤ depth (M * M + 1) + (k + 1) + depth S :=
    Nat.le_trans (LibAccClosedBound.depth_mul _ _)
      (Nat.add_le_add_right (Nat.le_trans (LibAccClosedBound.depth_mul _ _) (Nat.add_le_add_left (depth_two_pow k) _)) _)
  have hQ := LibAccFqLayer.pow_le (Nat.mul_le_mul_left (cC M M ((M * M + 1) * (d + 2 + 1))) hdB) (kKm ((M * M + 1) * (d + 2 + 1)))
  have hB1 : 1 ≤ (M * M + 1) * 2 ^ k * S := Nat.le_trans (Nat.le_add_left 1 n') hn
  obtain ⟨_, _, _, hKp, _, _, hFs⟩ := model_hyps n' M _ (orRest k f) hm1 (Nat.le_trans hf1 (max_le' h2k hfan)) hB1 hMB
  exact ⟨hB1, hFs⟩

theorem bnd_q (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d) :
    depth ((topQ (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1))) (kAt (psUp facF M).length (psUp facF M) 1 ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)) (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))) + 1)))))) ≤ depth (M + 1) * (2 * (depth 2 + ((cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)))) + 1) + 1 := by
  have hm := bnd_m n' k M d f hM hmod hd
  have hps : ∀ i, i < (psUp facF M).length → nthD (psUp facF M) i ≤ M := (sat_ps n' k M d f hmod).2
  have hFs := (sat_seeds n' k M d f hmod).2
  have hkd : 1 ≤ M := Nat.le_trans (Nat.le_succ 1) hM
  refine Nat.le_trans (q_bits (M + 1) _ _ _ _ (b1_glOf _ _ _ _ _ _ _ (satB_pos n' k M f) _)
    (allKle_glOf _ _ _ _ M _ _ hkd hps _) (Nat.succ_le_succ (kAt_le _ _ _ M hkd hps _)) ?hs) ?fin
  case hs =>
    rw [lenS_cntL, len_prod]
    exact prodN_glOf_pos _ _ _ _ _ _ _ _ hFs _
  case fin =>
    have hs1 : 1 ≤ (lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1))))) := by
      rw [lenS_cntL, len_prod]
      exact prodN_glOf_pos _ _ _ _ _ _ _ _ hFs _
    have hmono := dn_len_mono (layT (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1
        (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) [])
      (layT (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1
        (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1)) [])
      (bdOf (maxEF facF (wrapA (tr n' (orRest k f)))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1))) 1 (lenS (prodL' (vecsOf (seedD (eOf (satB n' k M f)) (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length (psUp facF M) 1 (satB n' k M f) (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1)))))
      (b1_glOf _ _ _ _ _ _ (maxEF facF (wrapA (tr n' (orRest k f)))) (satB_pos n' k M f) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f)))) + 1)) hs1
      (by rw [len_layT, len_layT, len_glOf, len_glOf]; exact Nat.le_succ _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.le_trans (LibAccClosedBound.depth_mul _ _) (Nat.add_le_add_left
        (Nat.le_trans (LibAccFieldCost38.depth_mono hmono) hm) _))) 1)) 1

end LibAccFieldCost80

#print axioms LibAccFieldCost80.dn_len_mono
#print axioms LibAccFieldCost80.len_layT
#print axioms LibAccFieldCost80.sat_ps
#print axioms LibAccFieldCost80.sat_seeds
#print axioms LibAccFieldCost80.bnd_q
