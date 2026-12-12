/-
  hodge/Seed70.lean — T41 cycle 790 (goal G501): the m = 70 seed [1, 29, 43, 45, 57] (Seeds5; it carries 5 of the
  6 open orbits at m = 140 through Triple-gluing and scaling by 2) satisfies
    seed ⊔ [15, 25, 65]  =  QFam(q = 5, k = 14, a = 1) ⊔ [25, 45]          (as multisets),
  with [15, 25, 65] = 5·[3, 5, 13] (the sporadic m = 14 triple of Len3Class, ScaleBal) and [25, 45] a
  complementary pair. A relation among characters (all of odd length 3, 5 or of length 6, 2 — not all are cycle
  classes); balance of the seed follows by cancellation (bal_cancel), with no rfl over m = 70 units.

  Lean 4 core plus hodge/QFam (qfam_bal), hodge/ScaleBal (scale_bal), hodge/QFamHalf (bal_congr), hodge/PairBal.
-/
import hodge.QFamHalf

namespace Seed70
open Indecomp HalfGeneral BalAppend PairBal PermSum QFam QFamHalf ScaleBal

set_option maxRecDepth 100000 in
theorem tri14 : bal 14 [3, 5, 13] = true := rfl

theorem t70 : bal (5 * 14) (scl 5 [3, 5, 13]) = true := scale_bal 5 14 (Nat.succ_pos 4) (Nat.succ_pos 13) _ tri14

theorem q70 : bal (5 * 14) (gl (fun i => 1 + i * 14) 5 ++ [5 * 14 - 5 * 1]) = true :=
  qfam_bal 5 14 1 (Nat.succ_pos 4) (Nat.succ_pos 0) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl))

theorem p70 : bal 70 [25, 45] = true := pair_bal 69 25 45 rfl (Nat.succ_pos 24) (Nat.succ_pos 44)

theorem seed70 : bal 70 [1, 29, 43, 45, 57] = true := by
  have big := bal_append _ _ _ q70 p70
  have T : bal 70 [15, 25, 65] = true := t70
  apply bal_cancel _ [15, 25, 65] _ T
  apply bal_congr _ _ _ _ _ big
  · intro t
    show tsum 70 t ([57, 43, 29, 15, 1] ++ [65] ++ [25, 45]) = tsum 70 t ([15, 25, 65] ++ [1, 29, 43, 45, 57])
    rw [tsum_app, tsum_app, tsum_app]
    show (t * 57) % 70 + ((t * 43) % 70 + ((t * 29) % 70 + ((t * 15) % 70 + ((t * 1) % 70 + 0))))
        + ((t * 65) % 70 + 0) + ((t * 25) % 70 + ((t * 45) % 70 + 0))
      = (t * 15) % 70 + ((t * 25) % 70 + ((t * 65) % 70 + 0))
        + ((t * 1) % 70 + ((t * 29) % 70 + ((t * 43) % 70 + ((t * 45) % 70 + ((t * 57) % 70 + 0)))))
    lib_nat
  · rfl

end Seed70

#print axioms Seed70.tri14
#print axioms Seed70.t70
#print axioms Seed70.q70
#print axioms Seed70.p70
#print axioms Seed70.seed70
