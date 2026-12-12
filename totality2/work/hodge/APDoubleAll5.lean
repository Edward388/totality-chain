/-
  hodge/APDoubleAll5.lean — T41 cycle 290 (goal G33): the d = 5 APDouble character (a = 1) is balanced and
  irreducible for every p ≥ 9: m = 100 + 20r (p = 10 + 2r) and m = 90 + 20r (p = 9 + 2r).
-/
import hodge.APDouble
import hodge.APDoubleIrr5

namespace APDoubleAll5
open Indecomp APPairIrrGen APDouble APDoubleIrr5


set_option maxHeartbeats 4000000 in
theorem d5e_list (r : Nat) : apL (3 + 1 + 1) 1 (19 + 4 * r + 1) ++ [(3 + 1 + 1) * 1 + (50 + 10 * r), 90 + 20 * r]
    = APDoubleIrr5.coE.map (evE r) := by
  show [1 + 0 * (19 + 4 * r + 1), 1 + 1 * (19 + 4 * r + 1), 1 + 2 * (19 + 4 * r + 1), 1 + 3 * (19 + 4 * r + 1), 1 + 4 * (19 + 4 * r + 1), (3 + 1 + 1) * 1 + (50 + 10 * r), 90 + 20 * r] = [1 + 0 * r, 21 + 4 * r, 41 + 8 * r, 61 + 12 * r, 81 + 16 * r, 55 + 10 * r, 90 + 20 * r]
  rw [(show 1 + 0*(19 + 4*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 19) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(19 + 4*(r) + 1) = 21 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 19) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 21) (.mul (.lit 4) (.var 0))) rfl), (show 1 + 2*(19 + 4*(r) + 1) = 41 + 8*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 19) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 41) (.mul (.lit 8) (.var 0))) rfl), (show 1 + 3*(19 + 4*(r) + 1) = 61 + 12*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.add (.lit 19) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 61) (.mul (.lit 12) (.var 0))) rfl), (show 1 + 4*(19 + 4*(r) + 1) = 81 + 16*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 4) (.add (.add (.lit 19) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 81) (.mul (.lit 16) (.var 0))) rfl), (show (3 + 1 + 1)*1 + (50 + 10*(r)) = 55 + 10*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 50) (.mul (.lit 10) (.var 0)))) (.add (.lit 55) (.mul (.lit 10) (.var 0))) rfl)]

theorem d5e_both (r : Nat) :
    bal (50 + 10 * r + (50 + 10 * r)) (APDoubleIrr5.coE.map (evE r)) = true ∧
    indec (98 + 20 * r + 2) (APDoubleIrr5.coE.map (evE r)) = true := by
  refine ⟨?_, APDoubleIrr5.d5_even r⟩
  rw [← d5e_list r]
  exact ap_double_bal 3 (19 + 4 * r) (50 + 10 * r) 1 (90 + 20 * r)
    (show (3 + 1 + 1)*(19 + 4*(r) + 1) = 50 + 10*(r) + (50 + 10*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.add (.add (.lit 19) (.mul (.lit 4) (.var 0))) (.lit 1))) (.add (.add (.lit 50) (.mul (.lit 10) (.var 0))) (.add (.lit 50) (.mul (.lit 10) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (50 + 10*(r)) = (3 + 1 + 1)*1 + (1 + (44 + 10*(r))) from NatNorm.sound [r] (.add (.lit 50) (.mul (.lit 10) (.var 0))) (.add (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 44) (.mul (.lit 10) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (3 + 1 + 1)*1 + (3 + 1 + 1)*1 + (90 + 20*(r)) = 50 + 10*(r) + (50 + 10*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 90) (.mul (.lit 20) (.var 0)))) (.add (.add (.lit 50) (.mul (.lit 10) (.var 0))) (.add (.lit 50) (.mul (.lit 10) (.var 0)))) rfl)


set_option maxHeartbeats 4000000 in
theorem d5o_list (r : Nat) : apL (3 + 1 + 1) 1 (17 + 4 * r + 1) ++ [(3 + 1 + 1) * 1 + (45 + 10 * r), 80 + 20 * r]
    = APDoubleIrr5.coO.map (evE r) := by
  show [1 + 0 * (17 + 4 * r + 1), 1 + 1 * (17 + 4 * r + 1), 1 + 2 * (17 + 4 * r + 1), 1 + 3 * (17 + 4 * r + 1), 1 + 4 * (17 + 4 * r + 1), (3 + 1 + 1) * 1 + (45 + 10 * r), 80 + 20 * r] = [1 + 0 * r, 19 + 4 * r, 37 + 8 * r, 55 + 12 * r, 73 + 16 * r, 50 + 10 * r, 80 + 20 * r]
  rw [(show 1 + 0*(17 + 4*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 17) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(17 + 4*(r) + 1) = 19 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 17) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 19) (.mul (.lit 4) (.var 0))) rfl), (show 1 + 2*(17 + 4*(r) + 1) = 37 + 8*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 17) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 37) (.mul (.lit 8) (.var 0))) rfl), (show 1 + 3*(17 + 4*(r) + 1) = 55 + 12*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.add (.lit 17) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 55) (.mul (.lit 12) (.var 0))) rfl), (show 1 + 4*(17 + 4*(r) + 1) = 73 + 16*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 4) (.add (.add (.lit 17) (.mul (.lit 4) (.var 0))) (.lit 1)))) (.add (.lit 73) (.mul (.lit 16) (.var 0))) rfl), (show (3 + 1 + 1)*1 + (45 + 10*(r)) = 50 + 10*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 45) (.mul (.lit 10) (.var 0)))) (.add (.lit 50) (.mul (.lit 10) (.var 0))) rfl)]

theorem d5o_both (r : Nat) :
    bal (45 + 10 * r + (45 + 10 * r)) (APDoubleIrr5.coO.map (evE r)) = true ∧
    indec (88 + 20 * r + 2) (APDoubleIrr5.coO.map (evE r)) = true := by
  refine ⟨?_, APDoubleIrr5.d5_odd r⟩
  rw [← d5o_list r]
  exact ap_double_bal 3 (17 + 4 * r) (45 + 10 * r) 1 (80 + 20 * r)
    (show (3 + 1 + 1)*(17 + 4*(r) + 1) = 45 + 10*(r) + (45 + 10*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.add (.add (.lit 17) (.mul (.lit 4) (.var 0))) (.lit 1))) (.add (.add (.lit 45) (.mul (.lit 10) (.var 0))) (.add (.lit 45) (.mul (.lit 10) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (45 + 10*(r)) = (3 + 1 + 1)*1 + (1 + (39 + 10*(r))) from NatNorm.sound [r] (.add (.lit 45) (.mul (.lit 10) (.var 0))) (.add (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 39) (.mul (.lit 10) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (3 + 1 + 1)*1 + (3 + 1 + 1)*1 + (80 + 20*(r)) = 45 + 10*(r) + (45 + 10*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 3) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 80) (.mul (.lit 20) (.var 0)))) (.add (.add (.lit 45) (.mul (.lit 10) (.var 0))) (.add (.lit 45) (.mul (.lit 10) (.var 0)))) rfl)

end APDoubleAll5

#print axioms APDoubleAll5.d5e_both
#print axioms APDoubleAll5.d5o_both
