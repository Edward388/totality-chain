/-
  lib/acc/AccSatQP.lean — T46 shared library, P vs NP cell 3 at quasi-polynomial scale (PNP_MAP 91 step 936, route (b)
  padding, m = (log n)^c): the ACC0-SAT decision of AccSatD/AccSatTotal for witness formulas of size below 2^t.
    pow_le_base      a ≤ b ⇒ a^K ≤ b^K
    qp_cond          b ≤ t, 2a ≤ t, 2K ≤ C, t^C ≤ n'  ⇒  (a·(b + t))^K ≤ n'      (C ≥ 2·Km: the scale condition)
    sat_run_qp       size + leaves + fan-in + n' + 2 < 2^t and (A_t)^Km ≤ n' ⇒ satDec is the counted table phase,
                     count ≤ Ttab n'  (A_t = cC·(depth (M·M + 1) + k + 1 + t))
    sat_run_qpC      the same from qp_cond: witness size 2^t with t^C ≤ n', C ≥ 2·Km
    sat_cost_qp      total cost satCost ≤ Ttab n'·(1 + bc + cc) at the same scale
  The polynomial-scale modules (AccSatD, AccSatTotal, AccSatCostT) are unchanged.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostT

namespace LibAccSatQP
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
  LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccFactor LibAccModelTr LibAccPolAnd LibAccSymModel LibAccRestrict LibAccSatTable LibAccSymModel LibAccModelTr LibAccFactor LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccZetaTree LibAccSatTable LibAccTableCost LibAccSatD LibAccSatParam LibAccSatTotal LibAccSatCostT

theorem pow_le_base {a b : Nat} (h : a ≤ b) : ∀ K : Nat, a ^ K ≤ b ^ K
  | 0 => Nat.le_refl 1
  | K + 1 => Nat.mul_le_mul (pow_le_base h K) h

theorem pow_mul2 (t : Nat) : ∀ K : Nat, (t * t) ^ K = t ^ (2 * K)
  | 0 => rfl
  | K + 1 => by
    show (t * t) ^ K * (t * t) = t ^ (2 * K + 1 + 1)
    refine (congrArg (· * (t * t)) (pow_mul2 t K)).trans ?_
    show t ^ (2 * K) * (t * t) = t ^ (2 * K) * t * t
    generalize t ^ (2 * K) = P
    lib_nat

/-- **The scale condition**: witness size 2^t with t^C ≤ n' and C ≥ 2K. -/
theorem qp_cond (a b t K C n' : Nat) (hb : b ≤ t) (ha : 2 * a ≤ t) (hK : 2 * K ≤ C) (ht : 1 ≤ t) (hn : t ^ C ≤ n') :
    (a * (b + t)) ^ K ≤ n' := by
  have h1 : a * (b + t) ≤ a * (t + t) := Nat.mul_le_mul_left a (Nat.add_le_add_right hb t)
  have h2 : a * (t + t) = (2 * a) * t := by lib_nat
  have h3 : (2 * a) * t ≤ t * t := Nat.mul_le_mul_right t ha
  have h4 : a * (b + t) ≤ t * t := Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) h3)
  refine Nat.le_trans (pow_le_base h4 K) ?_
  refine Nat.le_trans (Nat.le_of_eq (pow_mul2 t K)) ?_
  exact Nat.le_trans (LibAccClosedArith.pw_le_r ht hK) hn

/-- **sat_run when the witness formula has size below 2^t.** -/
theorem sat_run_qp (n' k M d t : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hS : szA f + lvA f + fanA f + n' + 2 < 2 ^ t)
    (hA : (cC M M ((M * M + 1) * (d + 2 + 1)) * (depth (M * M + 1) + (k + 1) + t)) ^ kKm ((M * M + 1) * (d + 2 + 1)) ≤ n') :
    satDec n' k M f = (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).1 ∧
    (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).2 ≤ Ttab n' := by
  refine sat_run n' k M d f hM hmod hd (Nat.le_trans (pow_le_base ?_ _) hA)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (LibAccClosedArith.depth_min hS) _)

/-- **sat_run at quasi-polynomial scale**: size below 2^t, t^C ≤ n', C ≥ 2·Km. -/
theorem sat_run_qpC (n' k M d t C : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hS : szA f + lvA f + fanA f + n' + 2 < 2 ^ t)
    (hb : depth (M * M + 1) + (k + 1) ≤ t) (ha : 2 * cC M M ((M * M + 1) * (d + 2 + 1)) ≤ t)
    (hC : 2 * kKm ((M * M + 1) * (d + 2 + 1)) ≤ C) (ht : t ^ C ≤ n') :
    satDec n' k M f = (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).1 ∧
    (tabRun n' (satF n' k M (satB n' k M f) f) (satL n' k M (satB n' k M f) f)).2 ≤ Ttab n' :=
  sat_run_qp n' k M d t f hM hmod hd hS
    (qp_cond _ _ t _ C n' hb ha hC (Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_trans (Nat.le_add_left _ _) hb)) ht)

/-- **Total cost at quasi-polynomial scale.** -/
theorem sat_cost_qp (n' k M d t C : Nat) (f : AF) (hM : 2 ≤ M) (hmod : ModLe M f) (hd : dpA f ≤ d)
    (hS : szA f + lvA f + fanA f + n' + 2 < 2 ^ t)
    (hb : depth (M * M + 1) + (k + 1) ≤ t) (ha : 2 * cC M M ((M * M + 1) * (d + 2 + 1)) ≤ t)
    (hC : 2 * kKm ((M * M + 1) * (d + 2 + 1)) ≤ C) (ht : t ^ C ≤ n') (bc cc : Nat) :
    satCost n' k M f bc cc ≤ Ttab n' * (1 + bc + cc) := by
  have hP : 2 ^ n' ≤ Ttab n' := by
    show 2 ^ n' ≤ (2 * n' + 3) * 2 ^ n'
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 _))
  exact cost_le _ _ _ bc cc (Nat.le_trans (one_le_two_pow n') hP) (sat_run_qpC n' k M d t C f hM hmod hd hS hb ha hC ht).2 hP

end LibAccSatQP

#print axioms LibAccSatQP.pow_le_base
#print axioms LibAccSatQP.pow_mul2
#print axioms LibAccSatQP.qp_cond
#print axioms LibAccSatQP.sat_run_qp
#print axioms LibAccSatQP.sat_run_qpC
#print axioms LibAccSatQP.sat_cost_qp
