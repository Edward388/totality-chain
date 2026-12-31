/-
  T330 piece 3288. found/Pnp3288 -- chain 3, step C3-7 s4 (18t-8): the constants of the fold with the computed seeds.
  With the seed table FsQ e B (tF n R ps fac f Lm) of Pnp3286 every hypothesis of ff_consts (AccSatConsts) is met as
  soon as the prime list kd :: qsUp ps R consists of primes: the bound list is B1, every layer modulus is at most K + 1,
  and the seed count S = lenS PF is between 1 and (((K + 1)^(e + 1) (K + 1)^(e + 1))^t)^(Lm + 1) (ff_constsQ).
    * ff_constsQ.
  CIC dependence: none.
-/
import found.Pnp3286
import found.Pnp2937
namespace Found.Pnp3288
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD

/-- **the constants of the fold with the computed seed table.** -/
theorem ff_constsQ (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd K B Lm e : Nat)
    (hKd : kd ≤ K) (hKp : ∀ i, i < R → nthD ps i ≤ K) (hB1 : 1 ≤ B)
    (hP : ∀ q, LibAccMixedSeeds.MemN q (kd :: LibAccMixedSeeds.qsUp ps R) → 1 ≤ q ∧ LibZp.Prime1 q) :
    B1 (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) ∧
    AllKle (K + 1) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)) ∧
    1 ≤ lenS (PF n R ps fac f kd B Lm (Found.Pnp3286.FsQ e B (tF n R ps fac f Lm))) ∧
    lenS (PF n R ps fac f kd B Lm (Found.Pnp3286.FsQ e B (tF n R ps fac f Lm))) ≤
      (((K + 1) ^ (e + 1) * (K + 1) ^ (e + 1)) ^ (tF n R ps fac f Lm)) ^ (Lm + 1) :=
  LibAccSatConsts.ff_consts n R ps fac f kd K B Lm e (Found.Pnp3286.FsQ e B (tF n R ps fac f Lm)) hKd hKp hB1
    (Found.Pnp3286.hFs_Q _ hP e B (tF n R ps fac f Lm))

end Found.Pnp3288

#print axioms Found.Pnp3288.ff_constsQ
