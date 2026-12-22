/-
  lib/acc/AccFieldCost24.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F24: the assembly of the
  savings bound. The build cost bc is the sum of the counted parts (field build F9–F12, seeds F13–F14, prime list F15,
  slot compilation F16, copy count F18, modulus list F19, gate list F20, bound list F21, maxEF and tF F22, the LF table
  B19–B20), each bounded by its own polynomial; the per-call cost is callCost (msOf …) = |Gl| + 2 (F17). Taking
      P = (sum of the part bounds) + (|Gl| + 2)
  discharges both hypotheses of sat_save (parts are pairs (cost, bound) with PartsOK) (bc ≤ 2^n'·P since 2^n' ≥ 1, cc ≤ P), so
      satCost n' k M f bc cc ≤ 2^n'·(2n' + 3 + 2P)                                            (sat_save_parts)
  and with the copy cost from F17 (sat_save_call).
    sumC, sumB, PartsOK, sumC_le, one_le_pow2, le_pow2_mul, sat_save_parts, sat_save_call
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost23
import lib.acc.AccSatSave

namespace LibAccFieldCost24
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
  LibAccSatSave LibAccFieldCost17 LibAccFieldCost23

/-- the sum of the part costs (first components) and of their bounds (second components). -/
def sumC : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => p.1 + sumC l

def sumB : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => p.2 + sumB l

/-- every part is within its bound. -/
def PartsOK : List (Nat × Nat) → Prop
  | [] => True
  | p :: l => p.1 ≤ p.2 ∧ PartsOK l

theorem sumC_le : ∀ l : List (Nat × Nat), PartsOK l → sumC l ≤ sumB l
  | [], _ => Nat.le_refl 0
  | _ :: l, h => Nat.add_le_add h.1 (sumC_le l h.2)

theorem one_le_pow2 (n : Nat) : 1 ≤ 2 ^ n := pow2_mono (Nat.zero_le n)

theorem le_pow2_mul (n x : Nat) : x ≤ 2 ^ n * x :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm) (Nat.mul_le_mul_right x (one_le_pow2 n))

/-- **The savings bound with the build cost as a sum of bounded parts.** -/
theorem sat_save_parts (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (parts : List (Nat × Nat)) (hp : PartsOK parts) (cc Pc : Nat) (hcc : cc ≤ Pc) :
    satCost n' k M f (sumC parts) cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * (sumB parts + Pc)) :=
  (sat_save n' k M d f hM hmod hd hA (sumC parts) cc (sumB parts + Pc)
    (Nat.le_trans (sumC_le parts hp) (Nat.le_trans (Nat.le_add_right _ Pc) (le_pow2_mul n' _)))
    (Nat.le_trans hcc (Nat.le_add_left Pc _))).2

/-- **The same with the per-call cost of F17.** -/
theorem sat_save_call (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (parts : List (Nat × Nat)) (hp : PartsOK parts)
    (Gl : GL) (Bd : List (Nat × Nat)) (D N : Nat) (y : Int) :
    satCost n' k M f (sumC parts) (callCost (msOf Gl Bd D N) y) ≤
      2 ^ n' * (2 * n' + 3 + 2 * (sumB parts + (Gl.length + 2))) :=
  sat_save_parts n' k M d f hM hmod hd hA parts hp _ _ (Nat.le_of_eq (call_le Gl Bd D N y))

end LibAccFieldCost24

#print axioms LibAccFieldCost24.sumC_le
#print axioms LibAccFieldCost24.one_le_pow2
#print axioms LibAccFieldCost24.le_pow2_mul
#print axioms LibAccFieldCost24.sat_save_parts
#print axioms LibAccFieldCost24.sat_save_call
