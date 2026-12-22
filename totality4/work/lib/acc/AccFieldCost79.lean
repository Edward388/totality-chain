/-
  lib/acc/AccFieldCost79.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F79: the top modulus of
  the SYM call (topQ, AccSatCostB18) is at most sqNat P (depth2 Nn), Nn the final norm bound of the fold chain, when
  every layer prime is below P:
      lastD M (msOf Gl (tlB Bd) step) ≤ sqNat P (depth2 (DNfun2 (layT Gl σ) Bd D N).2)                (top_le)
      topQ Gl Bd k ss ≤ sqNat P (depth2 Nn)                                                          (topQ_le)
  and its bit length is at most depth P · (2·depth (2·Nn) + 1) + 1 (sq_bits, q_bits; depth_le of AccAmpDepth).
    top_le, topQ_le, sq_bits, q_bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost78

namespace LibAccFieldCost79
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

theorem top_le (P : Nat) : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N M : Nat) (σ : List (List (List Nat))),
    B1 Bd → AllKle P Gl → 1 ≤ N → M ≤ sqNat P (depth2 (DNfun2 (layT Gl σ) Bd D N).2) →
    LibAccSymSeed.lastD M (msOf Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)) ≤
      sqNat P (depth2 (DNfun2 (layT Gl σ) Bd D N).2)
  | [], _, _, _, _, _, _, _, _, hM => hM
  | (_, k, _, _) :: Gl, Bd, D, N, _, σ, hB, ⟨hk, hK⟩, hN, _ => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D := LibAccClosedArith.one_le_pow (one_le_aN _ _ (hdB_two Bd hB)) D
    have hN' : 1 ≤ N * aN (depth2 N) (hdB Bd).2 ^ D := Nat.le_trans hN (le_mul_r N _ h1)
    exact top_le P Gl (tlB Bd) _ _ (sqNat (k + 1) (depth2 (N * aN (depth2 N) (hdB Bd).2 ^ D))) (tlS σ) (tlB_B1 Bd hB) hK hN'
      (sq_mono2 (Nat.le_add_left 1 k) hk (depth2_mono (nN_mono _ _ _ _ (tlB_B1 Bd hB) hN')))

theorem topQ_le (P : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (k : Nat) (ss : List LibAccSatCostB16.Sig) (hB : B1 Bd) (hK : AllKle P Gl)
    (hk : k + 1 ≤ P) (hs : 1 ≤ LibAccTopOne.lenS ss) :
    topQ Gl Bd k ss ≤ sqNat P (depth2 (DNfun2 (layT Gl []) Bd 1 (LibAccTopOne.lenS ss)).2) :=
  top_le P Gl Bd 1 _ _ [] hB hK hs
    (sq_mono2 (Nat.le_add_left 1 k) hk (depth2_mono (nN_mono _ _ _ _ hB hs)))

theorem sq_bits (P j : Nat) : depth (sqNat P j) ≤ depth P * 2 ^ j + 1 := by
  rw [LibAccClosedArith.sqNat_pow]
  exact depth_of_b (b_pow (b_depth P) _)

theorem q_bits (P : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (k : Nat) (ss : List LibAccSatCostB16.Sig) (hB : B1 Bd) (hK : AllKle P Gl)
    (hk : k + 1 ≤ P) (hs : 1 ≤ LibAccTopOne.lenS ss) :
    depth (topQ Gl Bd k ss) ≤
      depth P * (2 * depth (2 * (DNfun2 (layT Gl []) Bd 1 (LibAccTopOne.lenS ss)).2) + 1) + 1 :=
  Nat.le_trans (LibAccFieldCost38.depth_mono (topQ_le P Gl Bd k ss hB hK hk hs))
    (Nat.le_trans (sq_bits _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (depth_le _)) 1))

end LibAccFieldCost79

#print axioms LibAccFieldCost79.top_le
#print axioms LibAccFieldCost79.topQ_le
#print axioms LibAccFieldCost79.sq_bits
#print axioms LibAccFieldCost79.q_bits
