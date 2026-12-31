/-
  lib/acc/AccDepRed7.lean — T46 shared library, P vs NP cell 5' (round 1554, Q2d step 5c, part 1). The node count
  ndA (AccNechCount) bounds the size szA (sz_le) and the fan-in fanA
  (fan_le) used by acc_sym_modelD, so one node bound gives both of its size hypotheses.
  Reuses max_le (AccEwAF4) and ndA, one_le_ndA (AccNechCount). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepRed6
import lib.acc.AccNechCount
namespace LibAccDepRed7
set_option autoImplicit false
open Found.Pnp815 (AF AFL szA szL)
open LibAccToLCShape (fanA fanL lenL)
open LibAccEwAF4 (max_le)
open LibAccNechCount (ndA ndL one_le_ndA)

theorem len_le : ∀ l : AFL, lenL l ≤ ndL l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show lenL l + 1 ≤ ndA f + ndL l
    rw [Nat.add_comm (ndA f)]
    exact Nat.add_le_add (len_le l) (one_le_ndA f)

mutual
theorem sz_le : ∀ f : AF, szA f ≤ ndA f
  | .var _ => Nat.zero_le 1
  | .neg f => Nat.succ_le_succ (sz_le f)
  | .andG l => Nat.succ_le_succ (szL_le l)
  | .orG l => Nat.succ_le_succ (szL_le l)
  | .modG _ l => Nat.succ_le_succ (szL_le l)
theorem szL_le : ∀ l : AFL, szL l ≤ ndL l
  | .nil => Nat.le_refl 0
  | .cons f l => Nat.add_le_add (sz_le f) (szL_le l)
end

mutual
theorem fan_le : ∀ f : AF, fanA f ≤ ndA f
  | .var _ => Nat.zero_le 1
  | .neg f => Nat.le_trans (fan_le f) (Nat.le_succ _)
  | .andG l => max_le _ _ _ (Nat.le_trans (len_le l) (Nat.le_succ _)) (Nat.le_trans (fanL_le l) (Nat.le_succ _))
  | .orG l => max_le _ _ _ (Nat.le_trans (len_le l) (Nat.le_succ _)) (Nat.le_trans (fanL_le l) (Nat.le_succ _))
  | .modG _ l => max_le _ _ _ (Nat.le_trans (len_le l) (Nat.le_succ _)) (Nat.le_trans (fanL_le l) (Nat.le_succ _))
theorem fanL_le : ∀ l : AFL, fanL l ≤ ndL l
  | .nil => Nat.le_refl 0
  | .cons f l => max_le _ _ _ (Nat.le_trans (fan_le f) (Nat.le_add_right _ _))
      (Nat.le_trans (fanL_le l) (by show ndL l ≤ ndA f + ndL l; rw [Nat.add_comm]; exact Nat.le_add_right _ _))
end

end LibAccDepRed7

#print axioms LibAccDepRed7.len_le
#print axioms LibAccDepRed7.sz_le
#print axioms LibAccDepRed7.szL_le
#print axioms LibAccDepRed7.fan_le
#print axioms LibAccDepRed7.fanL_le
