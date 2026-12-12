/-
  hodge/Prim144.lean — T41 cycle 784 (goal G495 = G491b): the four primitive length-5 pieces at m = 144 are each
  Triple(x) glued (Glue) to a balanced length-4 character: [x, x + 72] ⊔ R with R ⊔ [2x] balanced. For three of
  them R ⊔ [2x] is a twist of QFam (q = 3) or QFamHalf (q = 2) (computation); for the fourth it is
  [6, 32, 114, 136] = 2·[3, 16, 57, 68] (m = 72). Leaves by rfl, assembly by Glue.glue.

  Lean 4 core plus hodge/Glue, rfl.
-/
import hodge.Glue

namespace Prim144
open Indecomp Glue

set_option maxRecDepth 100000 in
theorem prim0 : bal 144 ([1, 73] ++ [50, 98, 138]) = true :=
  glue 143 142 [1, 73] [50, 98, 138] (Nat.succ_pos 141) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 142) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem prim1 : bal 144 ([1, 73] ++ [74, 76, 136]) = true :=
  glue 143 142 [1, 73] [74, 76, 136] (Nat.succ_pos 141) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 142) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem prim2 : bal 144 ([69, 141] ++ [2, 50, 98]) = true :=
  glue 143 6 [69, 141] [2, 50, 98] (Nat.succ_pos 5) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 6) (Nat.le_of_ble_eq_true rfl)) rfl rfl
set_option maxRecDepth 100000 in
theorem prim3 : bal 144 ([3, 75] ++ [32, 114, 136]) = true :=
  glue 143 138 [3, 75] [32, 114, 136] (Nat.succ_pos 137) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 138) (Nat.le_of_ble_eq_true rfl)) rfl rfl

end Prim144

#print axioms Prim144.prim0
#print axioms Prim144.prim1
#print axioms Prim144.prim2
#print axioms Prim144.prim3
