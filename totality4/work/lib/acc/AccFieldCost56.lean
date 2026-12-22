/-
  lib/acc/AccFieldCost56.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F56: the structural
  hypotheses of LFC_bits (AccFieldCost47) hold on the actual gate list glOf S R ps kd B t L:
      GLK K B t (glOf …)          when kd and the primes nthD ps i are ≤ K                         (glK_glOf)
      GmOK |S| (glOf …)           every layer has |S| gates                                       (gmOK_glOf)
      AllPos (vecsOf Fs (glOf …)) every seed list is nonempty (SeedOK, AccMixedSeeds)              (allPos_glOf)
  and, with these, the level condition ShJ (depth2 nF) |S| of shJ_of (AccFieldCost37) (shJ_glOf).
    glK_glOf, gmOK_glOf, allPos_glOf, shJ_glOf
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost55

namespace LibAccFieldCost56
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
  LibAccSymClosedM LibAccSatCostB1 LibAccSatCostB20 LibAccFieldCost37

theorem glK_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd K B t : Nat) (hkd : kd ≤ K)
    (hps : ∀ i, i < R → nthD ps i ≤ K) : ∀ L, GLK K B t (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => ⟨⟨kAt_le R ps kd K hkd hps (L + 1), Nat.le_refl B, Nat.le_refl t⟩, glK_glOf S R ps kd K B t hkd hps L⟩

theorem gmOK_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd B t : Nat) :
    ∀ L, GmOK S.length (glOf S R ps kd B t L)
  | 0 => trivial
  | L + 1 => ⟨Nat.le_of_eq (len_layerOf S (L + 1)), gmOK_glOf S R ps kd B t L⟩

theorem allPos_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd B t e : Nat) (Fs : Nat → List (List (List Nat)))
    (hF : ∀ q, MemN q (kd :: qsUp ps R) → SeedOK e B t (Fs q) q) : ∀ L, AllPos (vecsOf Fs (glOf S R ps kd B t L))
  | 0 => trivial
  | L + 1 => by
    refine ⟨?_, allPos_glOf S R ps kd B t e Fs hF L⟩
    show 1 ≤ cntL (Fs (kAt R ps kd (L + 1)))
    rw [(hF _ (kAt_mem R ps kd (L + 1))).2.1]
    exact LibAccClosedArith.one_le_pow (Nat.mul_le_mul (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 _) _)
      (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 _) _)) t

/-- **The level condition on the actual gate list.** -/
theorem shJ_glOf (S : List Slot) (R : Nat) (ps : List Nat) (kd B t E L N : Nat) (hB : 1 ≤ B) (hN : 1 ≤ N) :
    ShJ (depth2 (nF (glOf S R ps kd B t L) (bdOf E (glOf S R ps kd B t L)) 1 N)) S.length
      (glOf S R ps kd B t L) (bdOf E (glOf S R ps kd B t L)) 1 N :=
  shJ_of S.length _ _ 1 N (b1_glOf S R ps kd B t E hB L) hN (gmOK_glOf S R ps kd B t L)

end LibAccFieldCost56

#print axioms LibAccFieldCost56.glK_glOf
#print axioms LibAccFieldCost56.gmOK_glOf
#print axioms LibAccFieldCost56.allPos_glOf
#print axioms LibAccFieldCost56.shJ_glOf
