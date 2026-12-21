/-
  lib/acc/AccSatLg.lean — T46 shared library, P vs NP cell 3, route (b) at quasi-polynomial scale in the form of
  window 5's found/Pnp2290 (qpT c a n = (a + 1)·2^((lg n + 1)^c), m n = (lg n + 1)^C'): L stands for lg n + 1.
  Number of variables m = L^C' = n' + k (k absorbed), witness formula of polynomial size: below 2^(a·L) with a ≤ L.
    add_cancel_r   x + k ≤ y + k ⇒ x ≤ y
    lg_cond        a ≤ L, n' + k = L^C', L^(2C) + k ≤ L^C'  ⇒  (a·L)^C ≤ n'
    sat_run_lg     size + leaves + fan-in + n' + 2 < 2^(a·L), the constant conditions at t = a·L, C ≥ 2·Km and the
                   two conditions above ⇒ satDec is the counted table phase, count ≤ Ttab n'
    sat_cost_lg    total cost satCost ≤ Ttab n'·(1 + bc + cc) under the same conditions
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatQP

namespace LibAccSatLg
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

theorem add_cancel_r (x y : Nat) : ∀ k : Nat, x + k ≤ y + k → x ≤ y
  | 0, h => h
  | k + 1, h => add_cancel_r x y k (Nat.le_of_succ_le_succ h)

theorem lg_cond (a L C C' k n' : Nat) (haL : a ≤ L) (hm : n' + k = L ^ C') (hk : L ^ (2 * C) + k ≤ L ^ C') :
    (a * L) ^ C ≤ n' := by
  refine Nat.le_trans (LibAccSatQP.pow_le_base (Nat.mul_le_mul_right L haL) C) ?_
  refine Nat.le_trans (Nat.le_of_eq (LibAccSatQP.pow_mul2 L C)) ?_
  exact add_cancel_r _ _ k (Nat.le_trans hk (Nat.le_of_eq hm.symm))

/-- **sat_run at the scale of Pnp2290** (L = lg n + 1, m = L^C' variables, witness size below 2^(a·L)). -/
theorem sat_run_lg (n' k M d a L C C' : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hS : szA f + lvA f + fanA f + n' + 2 < 2 ^ (a * L))
    (hb : depth (M * M + 1) + (k + 1) ≤ a * L) (ha : 2 * cC M M ((M * M + 1) * (d + 2 + 1)) ≤ a * L)
    (hC : 2 * kKm ((M * M + 1) * (d + 2 + 1)) ≤ C)
    (haL : a ≤ L) (hm : n' + k = L ^ C') (hk : L ^ (2 * C) + k ≤ L ^ C') :
    satDec n' k M f = (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).1 ∧
    (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).2 ≤ Ttab n' :=
  sat_run_qpC n' k M d (a * L) C f hM hmod hd hS hb ha hC (lg_cond a L C C' k n' haL hm hk)

/-- **Total cost at the scale of Pnp2290.** -/
theorem sat_cost_lg (n' k M d a L C C' : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hS : szA f + lvA f + fanA f + n' + 2 < 2 ^ (a * L))
    (hb : depth (M * M + 1) + (k + 1) ≤ a * L) (ha : 2 * cC M M ((M * M + 1) * (d + 2 + 1)) ≤ a * L)
    (hC : 2 * kKm ((M * M + 1) * (d + 2 + 1)) ≤ C)
    (haL : a ≤ L) (hm : n' + k = L ^ C') (hk : L ^ (2 * C) + k ≤ L ^ C') (bc cc : Nat) :
    satCost n' k M f bc cc ≤ Ttab n' * (1 + bc + cc) :=
  sat_cost_qp n' k M d (a * L) C f hM hmod hd hS hb ha hC (lg_cond a L C C' k n' haL hm hk) bc cc

end LibAccSatLg

#print axioms LibAccSatLg.add_cancel_r
#print axioms LibAccSatLg.lg_cond
#print axioms LibAccSatLg.sat_run_lg
#print axioms LibAccSatLg.sat_cost_lg
