/-
  T330 piece 2938. found/Pnp2938 -- cell 3, step C3-5: one bound on all fold moduli.
  ms_le_all: if every layer prime is below P (AllKle of AccMixedSize), the bound list is B1 and N >= 1, then every
  modulus of the fold msOf Gl Bd D N is at most sqNat P (depth2 Nn), Nn the final norm parameter of DNfun2 - the same
  argument as lastD_le of AccMixedSize (the norm parameters only grow along the layers), for every entry. This is the
  bound Bm of conds_of (Pnp2936).
    * ms_le_all.
  CIC dependence: none.
-/
import found.Pnp2936
import lib.acc.AccMixedSize
namespace Found.Pnp2938
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize

/-- **Every fold modulus is at most sqNat P (depth2 Nn).** -/
theorem ms_le_all (P : Nat) : ∀ (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat) (σ : List (List (List Nat))),
    B1 Bd → AllKle P Gl → 1 ≤ N →
    Found.Pnp2936.AllLe (sqNat P (depth2 (DNfun2 (layT Gl σ) Bd D N).2)) (msOf Gl Bd D N)
  | [], _, _, _, _, _, _, _ => True.intro
  | (_, k, _, _) :: Gl, Bd, D, N, σ, hB, ⟨hk, hK⟩, hN => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D := LibAccClosedArith.one_le_pow (one_le_aN _ _ (hdB_two Bd hB)) D
    have hN' : 1 ≤ N * aN (depth2 N) (hdB Bd).2 ^ D := Nat.le_trans hN (le_mul_r N _ h1)
    have ih := ms_le_all P Gl (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
      (N * aN (depth2 N) (hdB Bd).2 ^ D) (tlS σ) (tlB_B1 Bd hB) hK hN'
    have hmono := nN_mono (layT Gl (tlS σ)) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
      (N * aN (depth2 N) (hdB Bd).2 ^ D) (tlB_B1 Bd hB) hN'
    have hsq : sqNat (k + 1) (depth2 N) ≤
        sqNat P (depth2 (DNfun2 (layT Gl (tlS σ)) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
          (N * aN (depth2 N) (hdB Bd).2 ^ D)).2) :=
      sq_mono2 (Nat.le_add_left 1 k) hk (depth2_mono (Nat.le_trans (le_mul_r N _ h1) hmono))
    exact ⟨hsq, ih⟩

end Found.Pnp2938

#print axioms Found.Pnp2938.ms_le_all
