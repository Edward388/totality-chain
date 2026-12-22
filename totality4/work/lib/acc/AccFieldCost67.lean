/-
  lib/acc/AccFieldCost67.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F67: the copy count and
  the norm bound of the model table of acc_sym_modelD (AccSatD) have bit length at most Q, the table bound
      Q = (cC M M ((M·M+1)(d+1)) · depth B)^kKm((M·M+1)(d+1)):
      lenS PF < 2^Q                                                                               (model_S)
      depth Nn ≤ Q                                                                                (model_N)
  from pf_lt (AccFieldCost29), nn_le (AccFieldCost39), model_hyps (AccFieldCost60), model_rest (AccFieldCost66) and
  bound_mono (AccSymModel) for R + 1 ≤ M·M + 1.
    model_S, model_N
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost66

namespace LibAccFieldCost67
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
  LibAccSatD LibAccSeedD LibAccFieldCost29 LibAccFieldCost39 LibAccFieldCost60 LibAccFieldCost66

theorem model_S (n M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hB : fanA f ≤ B) (hn : n + 1 ≤ B) (hMB : M * M ≤ B) (hsz : (M * M + 1) * (szA f + 1) ≤ 2 * B) :
    lenS (PF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n f)))) (seedD (eOf B) B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))))) < 2 ^ ((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) := by
  have hB1 : 1 ≤ B := Nat.le_trans (Nat.le_add_left 1 n) hn
  obtain ⟨hR, hcf, _, hKp, _, _, hFs⟩ := model_hyps n M B f hmod hB hB1 hMB
  obtain ⟨_, hsz', hdw, hE, hL, he⟩ := model_rest n M d B f hmod hd hsz hB1
  have h := pf_lt (n + 1) _ _ facF _ 1 M B (d + 1) M hR hcf (Nat.le_trans (by decide : 1 ≤ 2) hM) hKp hB1 hn hsz' hdw hE
    _ (eOf B) hL he _ hFs
  have hR2 : (psUp facF M).length ≤ M * M := len_psUp facF M (facF_ok M) M (Nat.le_refl M)
  exact Nat.lt_of_lt_of_le h (LibAccClosedArith.pw_le_r (Nat.le_succ 1)
    (bound_mono M M B hB1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ hR2))))

theorem model_N (n M d B : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hB : fanA f ≤ B) (hn : n + 1 ≤ B) (hMB : M * M ≤ B) (hsz : (M * M + 1) * (szA f + 1) ≤ 2 * B) :
    depth (DNfun2 (layT (glOf (toSlots (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f))) (psUp facF M).length (psUp facF M) 1 B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n f)))) + 1)) []) (bdOf (maxEF facF (wrapA (tr n f))) (glOf (toSlots (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f))) (psUp facF M).length (psUp facF M) 1 B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))) ((LmOf (psUp facF M).length (dpA (wrapA (tr n f)))) + 1))) 1 (lenS (PF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) 1 B (LmOf (psUp facF M).length (dpA (wrapA (tr n f)))) (seedD (eOf B) B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))))))).2 ≤ ((cC M M ((M * M + 1) * (d + 1)) * depth B) ^ kKm ((M * M + 1) * (d + 1))) := by
  have hB1 : 1 ≤ B := Nat.le_trans (Nat.le_add_left 1 n) hn
  obtain ⟨hR, hcf, _, hKp, _, _, hFs⟩ := model_hyps n M B f hmod hB hB1 hMB
  obtain ⟨_, hsz', hdw, hE, hL, he⟩ := model_rest n M d B f hmod hd hsz hB1
  have h := nn_le (n + 1) _ _ facF _ 1 M B (d + 1) M hR hcf (Nat.le_trans (by decide : 1 ≤ 2) hM) hKp hB1 hn hsz' hdw hE
    _ (eOf B) hL he _ hFs
  have hR2 : (psUp facF M).length ≤ M * M := len_psUp facF M (facF_ok M) M (Nat.le_refl M)
  exact Nat.le_trans h (bound_mono M M B hB1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ hR2)))

end LibAccFieldCost67

#print axioms LibAccFieldCost67.model_S
#print axioms LibAccFieldCost67.model_N
