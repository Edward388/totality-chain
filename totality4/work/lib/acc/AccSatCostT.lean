/-
  lib/acc/AccSatCostT.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  top level: the total cost of the ACC0-SAT decision in the counted model of AccTableCost/AccSatTotal. The table phase
  is counted by tabRun (≤ Ttab n' = (2n' + 3)·2^n' when A^Km ≤ n', sat_run); building the AND list satL and the SYM
  function satF costs bc steps, and anyF calls satF at most 2^n' times, each call costing at most cc steps. satCost adds
  the three; sat_cost: satCost ≤ Ttab n' · (1 + bc + cc). The counted versions of the build (facD, toSlots, glOf, vecsOf,
  prodL', symS, seedD) and of one satF call (majZ, nest, msOf) that give explicit polynomial bc and cc are the
  remaining pieces of M4 (in progress).
    satCost, cost_le, sat_cost
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatTotal

namespace LibAccSatCostT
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccZetaTree LibAccSatTable LibAccTableCost LibAccSatD LibAccSatParam LibAccSatTotal

/-- table phase + build + 2^n' calls of satF. -/
def satCost (n' k M : Nat) (f : AF) (bc cc : Nat) : Nat :=
  (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).2 + bc + 2 ^ n' * cc

theorem cost_le (T t P bc cc : Nat) (hT : 1 ≤ T) (ht : t ≤ T) (hP : P ≤ T) : t + bc + P * cc ≤ T * (1 + bc + cc) := by
  have hb : bc ≤ T * bc := Nat.le_trans (Nat.le_of_eq (Nat.one_mul bc).symm) (Nat.mul_le_mul_right bc hT)
  have h3 : P * cc ≤ T * cc := Nat.mul_le_mul_right cc hP
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add ht hb) h3) (Nat.le_of_eq ?_)
  lib_nat

/-- **Total cost of the ACC0-SAT decision**, with the build cost bc and the per-call cost cc. -/
theorem sat_cost (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (bc cc : Nat) :
    satCost n' k M f bc cc ≤ Ttab n' * (1 + bc + cc) := by
  have hP : 2 ^ n' ≤ Ttab n' := by
    show 2 ^ n' ≤ (2 * n' + 3) * 2 ^ n'
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 _))
  have hT : 1 ≤ Ttab n' := Nat.le_trans (one_le_two_pow n') hP
  exact cost_le _ _ _ bc cc hT (sat_run n' k M d f hM hmod hd hA).2 hP

end LibAccSatCostT

#print axioms LibAccSatCostT.cost_le
#print axioms LibAccSatCostT.sat_cost
