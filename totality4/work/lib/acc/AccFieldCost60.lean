/-
  lib/acc/AccFieldCost60.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F60: the structural
  hypotheses of LFC_closed (AccFieldCost57) for the model table of acc_sym_modelD (AccSatD): with the certificate primes
  psUp facF M, kd = 1, K = M, the wrapped formula wrapA (tr n f) and e = eOf B, the length condition, the certificate
  condition, primality and size of the primes, the fan-in and R ≤ B conditions and the seed conditions of the chosen seeds
  seedD hold (model_hyps). These are exactly the inputs LFC_closed needs besides the bit bounds.
    model_hyps
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost59

namespace LibAccFieldCost60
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

/-- the length condition, as a named proposition. -/
def ps_len_le (ps : List Nat) (R : Nat) : Prop := ps.length ≤ R

/-- **The structural hypotheses of the model table.** -/
theorem model_hyps (n M B : Nat) (f : AF) (hmod : ModLe M f) (hB : fanA f ≤ B) (hB1 : 1 ≤ B)
    (hMB : M * M ≤ B) :
    ps_len_le (psUp facF M) (psUp facF M).length ∧ ModsOK (CertP (psUp facF M) facF) (wrapA (tr n f)) ∧
      (∀ i, i < (psUp facF M).length → 1 ≤ nthD (psUp facF M) i ∧ Prime1 (nthD (psUp facF M) i)) ∧
      (∀ i, i < (psUp facF M).length → nthD (psUp facF M) i ≤ M) ∧ fanA (wrapA (tr n f)) ≤ B ∧ (psUp facF M).length ≤ B ∧
      (∀ q, MemN q (1 :: qsUp (psUp facF M) (psUp facF M).length) → SeedOK (eOf B) B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f)))))
        (seedD (eOf B) B (tF (n + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n f)) (LmOf (psUp facF M).length (dpA (wrapA (tr n f))))) q) q) := by
  have hf := facF_ok M
  have hR : (psUp facF M).length ≤ M * M := len_psUp facF M hf M (Nat.le_refl M)
  have hAll := allP_psUp facF M hf M (Nat.le_refl M)
  have hmods := mods_tr n M f hmod
  have hcf : ModsOK (CertP (psUp facF M) facF) (wrapA (tr n f)) :=
    mods_wrap _ _ (mods_mono _ _ (fun m h => certP_up facF M hf m h.1 h.2) _ hmods)
  have hps : ∀ i, i < (psUp facF M).length → 1 ≤ nthD (psUp facF M) i ∧ Prime1 (nthD (psUp facF M) i) :=
    fun i hi => (allN_nthD _ _ hAll i hi).1
  have hKp : ∀ i, i < (psUp facF M).length → nthD (psUp facF M) i ≤ M :=
    fun i hi => (allN_nthD _ _ hAll i hi).2
  have hB' : fanA (wrapA (tr n f)) ≤ B := fan_wrap _ B hB1 (by rw [fan_tr]; exact hB)

  have hf0 : 1 ≤ depth (4 * B) := depth_pos (Nat.le_trans hB1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
    (Nat.mul_le_mul_right B (by decide : 1 ≤ 4))))
  have hP : AllPr (1 :: qsUp (psUp facF M) (psUp facF M).length) :=
    ⟨⟨Nat.le_refl 1, prime1_one⟩, LibAccMixedSem.allPr_qsUp _ _ hps _ (Nat.le_refl _)⟩
  exact ⟨Nat.le_refl _, hcf, hps, hKp, hB', Nat.le_trans hR hMB, seeds_ok _ B _ _ hP⟩

end LibAccFieldCost60

#print axioms LibAccFieldCost60.model_hyps
