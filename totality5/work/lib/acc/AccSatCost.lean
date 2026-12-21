/-
  lib/acc/AccSatCost.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, toward C2b): the operation count of the
  table phase of satDec. opsT n' l := l·n' + n'·2^n' + 2^n' (insertions of l terms over n' variables, the zeta
  additions, the leaf reads):
      ops_mono      opsT is monotone in n' and in l
      sat_ops       if A^Km ≤ n' (A the constant of sat_dec), the table phase of satDec n' k M f takes at most
                    (2n' + 1)·2^n' operations
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatList

namespace LibAccSatCost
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD LibAccSatParam

/-- the operation count of one table pass. -/
def opsT (n' l : Nat) : Nat := l * n' + n' * 2 ^ n' + 2 ^ n'

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := LibAccClosedArith.pw_le_r (Nat.le_succ 1) h

/-- **Monotone in both arguments.** -/
theorem ops_mono {n m l l' : Nat} (hn : n ≤ m) (hl : l ≤ l') : opsT n l ≤ opsT m l' :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hl hn) (Nat.mul_le_mul hn (pow2_mono hn))) (pow2_mono hn)

/-- **The table phase of satDec.** -/
theorem sat_ops (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n') :
    opsT n' (lenL (satL n' k M (satB n' k M f) f)) ≤ (2 * n' + 1) * 2 ^ n' :=
  work_le n' _ (Nat.le_of_lt (Nat.lt_of_lt_of_le (sat_dec n' k M d f hM hmod hd).1 (pow2_mono hA)))

end LibAccSatCost

#print axioms LibAccSatCost.pow2_mono
#print axioms LibAccSatCost.ops_mono
#print axioms LibAccSatCost.sat_ops
