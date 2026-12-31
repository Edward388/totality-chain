/-
  T330 piece 3290. found/Pnp3290 -- chain 3, step C3-7 s4 (18t-9): the constants of the SAT instance with the computed
  seed table. For the SAT instance of AccSatD (kd = 1, K = M, B = satB) the prime list 1 :: qsUp (psUp facF M) R is a
  list of primes (as in sat_consts of AccSatConsts), so ff_constsQ (Pnp3288) applies with Fs = FsQ e B t: the bound
  list is B1, every modulus is at most M + 1, and the seed count of the fold with the computed seed table lies between
  1 and the same power as with seedD (sat_constsQ). So the decider can use the table computed by the front program
  instead of the defined seedD.
    * sat_hP, sat_constsQ.
  CIC dependence: none.
-/
import found.Pnp3288
import lib.acc.AccSatConsts
namespace Found.Pnp3290
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD

/-- the prime list of the SAT instance. -/
theorem sat_hP (M : Nat) : ∀ q, LibAccMixedSeeds.MemN q (1 :: LibAccMixedSeeds.qsUp (psUp facF M) (psUp facF M).length) →
    1 ≤ q ∧ LibZp.Prime1 q := by
  have hf := facF_ok M
  have hAll := allP_psUp facF M hf M (Nat.le_refl M)
  have hps : ∀ i, i < (psUp facF M).length → 1 ≤ nthD (psUp facF M) i ∧ Prime1 (nthD (psUp facF M) i) :=
    fun i hi => (allN_nthD _ _ hAll i hi).1
  have hP : LibAccMixedSeeds.AllPr (1 :: LibAccMixedSeeds.qsUp (psUp facF M) (psUp facF M).length) :=
    ⟨⟨Nat.le_refl 1, prime1_one⟩, LibAccMixedSem.allPr_qsUp _ _ hps _ (Nat.le_refl _)⟩
  exact fun q hq => LibAccMixedSem.allPr_mem _ q hP hq

/-- **the constants of the SAT instance with the computed seed table.** -/
theorem sat_constsQ (n' k M : Nat) (f : AF) (hM : 2 ≤ M) (e : Nat) :
    let t := (tF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) (LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))))
    let Lm := LmOf (psUp facF M).length (dpA (wrapA (tr n' (orRest k f))))
    B1 (bdOf (maxEF facF (wrapA (tr n' (orRest k f))))
      (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f)))) (psUp facF M).length
        (psUp facF M) 1 (satB n' k M f) t (Lm + 1))) ∧
    AllKle (M + 1) (glOf (toSlots (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))))
        (psUp facF M).length (psUp facF M) 1 (satB n' k M f) t (Lm + 1)) ∧
    1 ≤ lenS (PF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 (satB n' k M f) Lm
        (Found.Pnp3286.FsQ e (satB n' k M f) t)) ∧
    lenS (PF (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 (satB n' k M f) Lm
        (Found.Pnp3286.FsQ e (satB n' k M f) t)) ≤
      (((M + 1) ^ (e + 1) * (M + 1) ^ (e + 1)) ^ t) ^ (Lm + 1) := by
  intro t Lm
  have hf := facF_ok M
  have hAll := allP_psUp facF M hf M (Nat.le_refl M)
  have hKp : ∀ i, i < (psUp facF M).length → nthD (psUp facF M) i ≤ M :=
    fun i hi => (allN_nthD _ _ hAll i hi).2
  exact Found.Pnp3288.ff_constsQ (n' + 1) (psUp facF M).length (psUp facF M) facF (wrapA (tr n' (orRest k f))) 1 M
    (satB n' k M f) Lm e (Nat.le_trans (Nat.le_succ 1) hM) hKp (LibAccSatConsts.satB_pos n' k M f) (sat_hP M)

end Found.Pnp3290

#print axioms Found.Pnp3290.sat_hP
#print axioms Found.Pnp3290.sat_constsQ
