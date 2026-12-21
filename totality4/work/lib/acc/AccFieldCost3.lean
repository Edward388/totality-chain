/-
  lib/acc/AccFieldCost3.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F3: the
  one-step tower extension (stepD: asD or kumD) in the counted model. Model convention (as in AccSatCostB4's
  cost_coef and AccSatCostB22): every field operation of the current level costs 1, every comparison costs 1,
  every written cell of a product list costs 1.
    allTPC_cnt_le   building all N + 1-tuples over a list of length L ≥ 1 writes ≤ N·L^(N+1) cells
    asCC, asCC_val, asCC_le       the Artin–Schreier constant search: value asC F, count ≤ |els|·(e·(p1 + 2) + 2)
    kumCC, kumCC_val, kumCC_le    the Kummer constant search: value kumC F m, count ≤ |els|·(m + 3)
    stepAsC_le, stepKumC_le       one tower step costs ≤ p1·L^(p1+1) + |els|·(e·(p1 + 2) + 2), resp.
                                  N·L^(N+1) + |els|·(m + 3), where L^(·+1) is the size of the new field
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost2
import lib.acc.AccSatCostB22

namespace LibAccFieldCost3
open LibAccFieldStepD LibAccSatCostB22 LibKumTower

section AllTP
variable {R : Type}

theorem pow_succ_le (L : Nat) (hL : 1 ≤ L) (k : Nat) : L ^ k ≤ L ^ (k + 1) :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hL)

/-- **The cells written by allTP.** -/
theorem allTPC_cnt_le (els : List R) (hL : 1 ≤ LibKumUnits.len els) :
    ∀ N, (allTPC els N).2 ≤ N * LibKumUnits.len els ^ (N + 1)
  | 0 => Nat.zero_le _
  | N + 1 => by
    show (allTPC els N).2 + (prodC2 els (allTPC els N).1).2 ≤ (N + 1) * LibKumUnits.len els ^ (N + 1 + 1)
    rw [prodC2_cnt, allTPC_val, LibKumUnits.len_allTP]
    generalize hL' : LibKumUnits.len els = L at hL
    have ih : (allTPC els N).2 ≤ N * L ^ (N + 1) := hL' ▸ allTPC_cnt_le els (hL'.symm ▸ hL) N
    rw [Nat.succ_mul]
    refine Nat.add_le_add (Nat.le_trans ih (Nat.mul_le_mul_left N (pow_succ_le L hL (N + 1)))) ?_
    exact Nat.le_of_eq (Nat.mul_comm L (L ^ (N + 1)))

end AllTP

section Search
variable {R : Type}

/-- the Artin–Schreier constant search, counted (trace: e·(1 + (p1 + 1)) field operations, one comparison). -/
def asCC (F : FFData R) : R × Nat := findLC (asP F) (fun _ => F.e * (1 + (F.p1 + 1)) + 1) F.K.zero F.els

theorem asCC_val (F : FFData R) : (asCC F).1 = asC F := findLC_val _ _ _ _

theorem asCC_le (F : FFData R) : (asCC F).2 ≤ F.els.length * (F.e * (1 + (F.p1 + 1)) + 1 + 1) :=
  findLC_le _ _ _ _ (fun _ => Nat.le_refl _) _

/-- the Kummer constant search, counted (two comparisons and the power c^m: m field operations). -/
def kumCC (F : FFData R) (m : Nat) : R × Nat := findLC (kumP F m) (fun _ => m + 2) F.K.zero F.els

theorem kumCC_val (F : FFData R) (m : Nat) : (kumCC F m).1 = kumC F m := findLC_val _ _ _ _

theorem kumCC_le (F : FFData R) (m : Nat) : (kumCC F m).2 ≤ F.els.length * (m + 2 + 1) :=
  findLC_le _ _ _ _ (fun _ => Nat.le_refl _) _

/-- **One Artin–Schreier step.** -/
theorem stepAsC_le (F : FFData R) (hL : 1 ≤ LibKumUnits.len F.els) :
    (allTPC F.els F.p1).2 + (asCC F).2 ≤
      F.p1 * LibKumUnits.len F.els ^ (F.p1 + 1) + F.els.length * (F.e * (1 + (F.p1 + 1)) + 1 + 1) :=
  Nat.add_le_add (allTPC_cnt_le F.els hL F.p1) (asCC_le F)

/-- **One Kummer step.** -/
theorem stepKumC_le (F : FFData R) (N m : Nat) (hL : 1 ≤ LibKumUnits.len F.els) :
    (allTPC F.els N).2 + (kumCC F m).2 ≤ N * LibKumUnits.len F.els ^ (N + 1) + F.els.length * (m + 2 + 1) :=
  Nat.add_le_add (allTPC_cnt_le F.els hL N) (kumCC_le F m)

end Search

end LibAccFieldCost3

#print axioms LibAccFieldCost3.pow_succ_le
#print axioms LibAccFieldCost3.allTPC_cnt_le
#print axioms LibAccFieldCost3.asCC_val
#print axioms LibAccFieldCost3.asCC_le
#print axioms LibAccFieldCost3.kumCC_val
#print axioms LibAccFieldCost3.kumCC_le
#print axioms LibAccFieldCost3.stepAsC_le
#print axioms LibAccFieldCost3.stepKumC_le
