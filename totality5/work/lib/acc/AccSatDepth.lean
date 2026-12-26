/-
  lib/acc/AccSatDepth.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step C3 sizes; for window 5's
  register width W = 2 depth Bsat + depth Ssat + 3). The fold's norm bound is positive (dn2_pos), the modulus bound
  sqNat m j is positive (sqNat_pos), and a depth bound on Bsat · (S · Nn) bounds depth Bsat and depth S each
  (depth_parts), so model_depth of AccSatConsts bounds both.
    dn2_pos, depth_parts, sqNat_pos
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatConsts
namespace LibAccSatDepth
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD

/-- **The norm bound of the fold is positive**: with a B1 bound list, N >= 1 gives (DNfun2 T Bd D N).2 >= 1. -/
theorem dn2_pos : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat), B1 Bd → 1 ≤ N → 1 ≤ (DNfun2 T Bd D N).2
  | [], _, _, _, _, hN => hN
  | _ :: T, Bd, D, N, hB, hN =>
    dn2_pos T (tlB Bd) _ _ (tlB_B1 Bd hB)
      (Nat.le_trans hN (Nat.le_trans (Nat.le_of_eq (Nat.mul_one N).symm)
        (Nat.mul_le_mul_left N (LibAccClosedArith.one_le_pow (one_le_aN _ _ (hdB_two Bd hB)) D))))

/-- **Depth of the modulus bound and of the seed count, each alone**: with S >= 1, Nn >= 1 (dn2_pos) and
    depth (Bsat * (S * Nn)) <= A (ff_depth / model_depth), both depth Bsat <= A and depth S <= A. -/
theorem depth_parts (Bs S Nn A : Nat) (hB : 1 ≤ Bs) (hS : 1 ≤ S) (hN : 1 ≤ Nn) (h : depth (Bs * (S * Nn)) ≤ A) :
    depth Bs ≤ A ∧ depth S ≤ A := by
  have hSN : 1 ≤ S * Nn := Nat.mul_le_mul hS hN
  refine ⟨Nat.le_trans (LibAccClosedBound.depth_mono (Nat.le_trans (Nat.le_of_eq (Nat.mul_one Bs).symm) (Nat.mul_le_mul_left Bs hSN))) h, ?_⟩
  refine Nat.le_trans (LibAccClosedBound.depth_mono ?_) h
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one S).symm) (Nat.mul_le_mul_left S hN))
    (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hB))

/-- the modulus bound (K+1)^(2^j) is positive. -/
theorem sqNat_pos (m : Nat) (hm : 1 ≤ m) : ∀ j, 1 ≤ sqNat m j
  | 0 => hm
  | j + 1 => Nat.mul_le_mul (sqNat_pos m hm j) (sqNat_pos m hm j)

end LibAccSatDepth

#print axioms LibAccSatDepth.dn2_pos
#print axioms LibAccSatDepth.depth_parts
#print axioms LibAccSatDepth.sqNat_pos
