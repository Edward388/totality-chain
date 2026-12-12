/-
  hodge/Open21.lean — T41 cycle 834 (goal G544 = G541b, partial): the m = 21 orbit [1, 4, 10, 13, 16, 19] of Open20
  is QFam(q = 7, k = 3, a = 1) = [1, 4, 7, 10, 13, 16, 19] ⊔ [14] with the complementary pair {7, 14} removed:
    [7, 14] ⊔ [1, 4, 10, 13, 16, 19]  =  QFam(7, 3, 1)       (as multisets),
  so its balance follows by cancellation from qfam_bal. (A character relation; [7, 14] is a pair class.)
  The m = 20 orbit, the other m = 21 orbit and the six m = 24 orbits have no relation of this kind (computation).

  Lean 4 core plus hodge/QFam (qfam_bal), hodge/QFamHalf (bal_congr), hodge/PairBal, hodge/BalAppend.
-/
import hodge.QFamHalf

namespace Open21
open Indecomp HalfGeneral BalAppend PairBal PermSum QFam QFamHalf

theorem q21 : bal (7 * 3) (gl (fun i => 1 + i * 3) 7 ++ [7 * 3 - 7 * 1]) = true :=
  qfam_bal 7 3 1 (Nat.succ_pos 6) (Nat.succ_pos 0) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_ble_eq_true rfl))

theorem p21 : bal 21 [7, 14] = true := pair_bal 20 7 14 rfl (Nat.succ_pos 6) (Nat.succ_pos 13)

theorem o21 : bal 21 [1, 4, 10, 13, 16, 19] = true := by
  apply bal_cancel _ [7, 14] _ p21
  apply bal_congr _ _ _ _ _ q21
  · intro t
    show tsum 21 t ([19, 16, 13, 10, 7, 4, 1] ++ [14]) = tsum 21 t ([7, 14] ++ [1, 4, 10, 13, 16, 19])
    rw [tsum_app, tsum_app]
    show (t * 19) % 21 + ((t * 16) % 21 + ((t * 13) % 21 + ((t * 10) % 21 + ((t * 7) % 21 + ((t * 4) % 21
        + ((t * 1) % 21 + 0)))))) + ((t * 14) % 21 + 0)
      = (t * 7) % 21 + ((t * 14) % 21 + 0)
        + ((t * 1) % 21 + ((t * 4) % 21 + ((t * 10) % 21 + ((t * 13) % 21 + ((t * 16) % 21 + ((t * 19) % 21 + 0))))))
    lib_nat
  · rfl

end Open21

#print axioms Open21.q21
#print axioms Open21.p21
#print axioms Open21.o21
