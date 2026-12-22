/-
  lib/acc/AccFieldCost66.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F66: the remaining
  hypotheses of acc_sym_closed_mF (AccSymClosedMD) for the model table of acc_sym_modelD (AccSatD), from the hypotheses of
  acc_sym_modelD: the variable condition, n + 1 ≤ B, the size condition, the depth bound d + 1, the exponent bound M,
  Lm = LmOf R (dpA …) with (R+1)·dpA = Lm + 1, and e = eOf B with e + 1 = depth (4B) (model_rest). With model_hyps
  (AccFieldCost60) these are all inputs of pf_lt (AccFieldCost29) and nn_le (AccFieldCost39) for the model table.
    model_rest
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost65

namespace LibAccFieldCost66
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
  LibAccSatD LibAccSeedD

/-- **The remaining closed-table hypotheses of the model table.** -/
theorem model_rest (n M d B : Nat) (f : AF) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hsz : (M * M + 1) * (szA f + 1) ≤ 2 * B) (hB1 : 1 ≤ B) :
    VarsOK (n + 1) (wrapA (tr n f)) ∧ ((psUp facF M).length + 1) * szA (wrapA (tr n f)) ≤ 2 * B ∧ dpA (wrapA (tr n f)) ≤ d + 1 ∧
      maxEF facF (wrapA (tr n f)) ≤ M ∧ ((psUp facF M).length + 1) * dpA (wrapA (tr n f)) = LmOf (psUp facF M).length (dpA (wrapA (tr n f))) + 1 ∧
      eOf B + 1 = depth (4 * B) := by
  have hf := facF_ok M
  have hR : (psUp facF M).length ≤ M * M := len_psUp facF M hf M (Nat.le_refl M)
  have hv : VarsOK (n + 1) (wrapA (tr n f)) := vars_wrap _ _ (vars_tr n f)
  have hmods := mods_tr n M f hmod
  have hsz' : ((psUp facF M).length + 1) * szA (wrapA (tr n f)) ≤ 2 * B := by
    rw [sz_wrap, sz_tr]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hR)) hsz
  have hdw := dp_wrap (tr n f)
  rw [dp_tr] at hdw
  have hE : maxEF facF (wrapA (tr n f)) ≤ M :=
    maxEF_wrap facF M _ (maxEF_le facF M (fun m => 1 ≤ m ∧ m ≤ M) (fun m h => facMaxE_le facF M hf m h.1 h.2) _ hmods)
  have hf0 : 1 ≤ depth (4 * B) := depth_pos (Nat.le_trans hB1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
    (Nat.mul_le_mul_right B (by decide : 1 ≤ 4))))
  have hL : ((psUp facF M).length + 1) * dpA (wrapA (tr n f)) = LmOf (psUp facF M).length (dpA (wrapA (tr n f))) + 1 :=
    (pred_add _ (Nat.le_trans hdw.1 (le_mul_l (dpA (wrapA (tr n f))) ((psUp facF M).length + 1) (Nat.le_add_left 1 _)))).symm
  exact ⟨hv, hsz', Nat.le_trans hdw.2 (Nat.succ_le_succ hd), hE, hL, pred_add _ hf0⟩

end LibAccFieldCost66

#print axioms LibAccFieldCost66.model_rest
