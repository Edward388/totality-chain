/-
  lib/acc/AccSatSave.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request S2 (2026-12-20 11:21):
  the savings form of the ACC0-SAT cost. f has N = n' + k variables; k of them are absorbed by orRest into the SYM∘AND
  form and the table runs over the other n'. With an additive count (instead of the product bound of sat_cost) and build
  cost bc ≤ 2^n'·P, per-call cost cc ≤ P:
    cost_add              satCost ≤ Ttab n' + bc + 2^n'·cc
    sat_save              satDec is the table value and satCost ≤ 2^n'·(2n' + 3 + 2P)
    sat_save_N            n' + k = N  ⇒  2^k · satCost ≤ 2^N · (2n' + 3 + 2P)   (savings factor 2^k)
    sat_save_qp           the same under the quasi-polynomial size hypotheses of AccSatQP
  The polynomial P for bc and cc is the remaining part of M4 (AccSatCostB*, field build AccFieldCost*).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB22
import lib.acc.AccSatLg

namespace LibAccSatSave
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

theorem pow_add2 (a : Nat) : ∀ b, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pow_add2 a b]; generalize 2 ^ a = x; generalize 2 ^ b = y; lib_nat

theorem cost_add (n' k M : Nat) (f : AF) (bc cc : Nat)
    (ht : (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).2 ≤ Ttab n') :
    satCost n' k M f bc cc ≤ Ttab n' + bc + 2 ^ n' * cc :=
  Nat.add_le_add_right (Nat.add_le_add_right ht bc) _

theorem close (n' bc cc P T : Nat) (hT : T ≤ Ttab n') (hbc : bc ≤ 2 ^ n' * P) (hcc : cc ≤ P) :
    T + bc + 2 ^ n' * cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * P) := by
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add hT hbc) (Nat.mul_le_mul_left _ hcc)) (Nat.le_of_eq ?_)
  show (2 * n' + 3) * 2 ^ n' + 2 ^ n' * P + 2 ^ n' * P = 2 ^ n' * (2 * n' + 3 + 2 * P)
  generalize 2 ^ n' = X; lib_nat

/-- **The savings form of the SAT cost.** -/
theorem sat_save (n' k M d : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (bc cc P : Nat) (hbc : bc ≤ 2 ^ n' * P) (hcc : cc ≤ P) :
    satDec n' k M f = (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).1 ∧
      satCost n' k M f bc cc ≤ 2 ^ n' * (2 * n' + 3 + 2 * P) :=
  match sat_run n' k M d f hM hmod hd hA with
  | ⟨hv, ht⟩ => ⟨hv, close n' bc cc P _ ht hbc hcc⟩

theorem save_N (n' k N S P : Nat) (hN : n' + k = N) (hS : S ≤ 2 ^ n' * P) : 2 ^ k * S ≤ 2 ^ N * P := by
  rw [← hN, pow_add2]
  refine Nat.le_trans (Nat.mul_le_mul_left _ hS) (Nat.le_of_eq ?_)
  generalize 2 ^ n' = x; generalize 2 ^ k = y; lib_nat

/-- **Savings factor 2^k over N = n' + k variables.** -/
theorem sat_save_N (n' k M d N : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) *
        (depth (M * M + 1) + (k + 1) + depth (szA f + lvA f + fanA f + n' + 2))) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n')
    (hN : n' + k = N) (bc cc P : Nat) (hbc : bc ≤ 2 ^ n' * P) (hcc : cc ≤ P) :
    2 ^ k * satCost n' k M f bc cc ≤ 2 ^ N * (2 * n' + 3 + 2 * P) :=
  save_N n' k N _ _ hN (sat_save n' k M d f hM hmod hd hA bc cc P hbc hcc).2

/-- **The same under the quasi-polynomial size hypotheses.** -/
theorem sat_save_qp (n' k M d t C N : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hS : szA f + lvA f + fanA f + n' + 2 < 2 ^ t)
    (hb : depth (M * M + 1) + (k + 1) ≤ t) (ha : 2 * cC M M ((M * M + 1) * (d + 2 + 1)) ≤ t)
    (hC : 2 * kKm ((M * M + 1) * (d + 2 + 1)) ≤ C) (ht : t ^ C ≤ n') (hN : n' + k = N)
    (bc cc P : Nat) (hbc : bc ≤ 2 ^ n' * P) (hcc : cc ≤ P) :
    2 ^ k * satCost n' k M f bc cc ≤ 2 ^ N * (2 * n' + 3 + 2 * P) :=
  save_N n' k N _ _ hN (close n' bc cc P _ (sat_run_qpC n' k M d t C f hM hmod hd hS hb ha hC ht).2 hbc hcc)

end LibAccSatSave

#print axioms LibAccSatSave.pow_add2
#print axioms LibAccSatSave.cost_add
#print axioms LibAccSatSave.close
#print axioms LibAccSatSave.sat_save
#print axioms LibAccSatSave.save_N
#print axioms LibAccSatSave.sat_save_N
#print axioms LibAccSatSave.sat_save_qp
