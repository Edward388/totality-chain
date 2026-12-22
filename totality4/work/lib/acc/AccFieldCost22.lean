/-
  lib/acc/AccFieldCost22.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F22: the two remaining
  scalar arguments of the build. maxEF fac f walks the formula once and, at a MOD gate, takes the maximum over the
  factor list of the modulus (at most R entries); in the charged model of AccFieldCost16 with W = R + 2 per node and
  list step its cost is cF (R + 2) f, so
      maxECost f + (R + 3) ≤ 2·(szA f + lvA f)·(R + 3)                                          (maxE_le)
  tF n R ps fac f Lm = 3·depth (2(Lm + 1)·|S|) costs one length pass, two products and the bit search
  (charged (depth + 1)²); with the depth at most Z,
      tFCost s Lm ≤ s + 3 + (Z + 1)²    (s = |S|)                                              (tFCost_le)
    maxECost, maxE_le, tFCost, tFCost_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost21

namespace LibAccFieldCost22
open Found.Pnp815 LibAccCompose LibAccAmpDepth LibAccFieldCost16

/-- the charged cost of maxEF (charge R + 2 per node and list step). -/
def maxECost (R : Nat) (f : AF) : Nat := cF (R + 2) f

/-- **maxEF in the build.** -/
theorem maxE_le (R : Nat) (f : AF) : maxECost R f + (R + 3) ≤ 2 * (szA f + lvA f) * (R + 3) :=
  cF_le (R + 2) f

/-- the charged cost of tF: one length pass, two products, the bit search. -/
def tFCost (s Lm : Nat) : Nat := s + 3 + (depth (2 * (Lm + 1) * s) + 1) * (depth (2 * (Lm + 1) * s) + 1)

/-- **tF in the build.** -/
theorem tFCost_le (s Lm Z : Nat) (h : depth (2 * (Lm + 1) * s) ≤ Z) : tFCost s Lm ≤ s + 3 + (Z + 1) * (Z + 1) :=
  Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ h)) _

end LibAccFieldCost22

#print axioms LibAccFieldCost22.maxE_le
#print axioms LibAccFieldCost22.tFCost_le
