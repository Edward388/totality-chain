/-
  hodge/APDoubleAll.lean — T41 cycle 289 (goal G32): the AP_d + duplication-pair characters (a = 1) are balanced and
  irreducible, symbolically in r: d = 3 (m = 30 + 6r), d = 6 (m = 78 + 6r), d = 8 (m = 128 + 8r). Balance from
  APDouble.ap_double_bal, irreducibility from APDoubleIrr; the lists are matched by NatNorm.
-/
import hodge.APDouble
import hodge.APDoubleIrr

namespace APDoubleAll
open Indecomp APPairIrrGen APDouble


theorem d3_list (r : Nat) : apL (1 + 1 + 1) 1 (9 + 2 * r + 1) ++ [(1 + 1 + 1) * 1 + (15 + 3 * r), 24 + 6 * r]
    = APDoubleIrr.co3.map (ev r) := by
  show [1 + 0 * (9 + 2 * r + 1), 1 + 1 * (9 + 2 * r + 1), 1 + 2 * (9 + 2 * r + 1), (1 + 1 + 1) * 1 + (15 + 3 * r), 24 + 6 * r] = [1 + 0 * r, 11 + 2 * r, 21 + 4 * r, 18 + 3 * r, 24 + 6 * r]
  rw [(show 1 + 0*(9 + 2*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 9) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(9 + 2*(r) + 1) = 11 + 2*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 9) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 11) (.mul (.lit 2) (.var 0))) rfl), (show 1 + 2*(9 + 2*(r) + 1) = 21 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 9) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 21) (.mul (.lit 4) (.var 0))) rfl), (show (1 + 1 + 1)*1 + (15 + 3*(r)) = 18 + 3*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 15) (.mul (.lit 3) (.var 0)))) (.add (.lit 18) (.mul (.lit 3) (.var 0))) rfl)]

/-- **d = 3: balanced and irreducible.** -/
theorem d3_both (r : Nat) :
    bal (15 + 3 * r + (15 + 3 * r)) (APDoubleIrr.co3.map (ev r)) = true ∧
    indec (28 + 6 * r + 2) (APDoubleIrr.co3.map (ev r)) = true := by
  refine ⟨?_, APDoubleIrr.d3_indec r⟩
  rw [← d3_list r]
  exact ap_double_bal 1 (9 + 2 * r) (15 + 3 * r) 1 (24 + 6 * r)
    (show (1 + 1 + 1)*(9 + 2*(r) + 1) = 15 + 3*(r) + (15 + 3*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.add (.add (.lit 9) (.mul (.lit 2) (.var 0))) (.lit 1))) (.add (.add (.lit 15) (.mul (.lit 3) (.var 0))) (.add (.lit 15) (.mul (.lit 3) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (15 + 3*(r)) = (1 + 1 + 1)*1 + (1 + (11 + 3*(r))) from NatNorm.sound [r] (.add (.lit 15) (.mul (.lit 3) (.var 0))) (.add (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 11) (.mul (.lit 3) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (1 + 1 + 1)*1 + (1 + 1 + 1)*1 + (24 + 6*(r)) = 15 + 3*(r) + (15 + 3*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 24) (.mul (.lit 6) (.var 0)))) (.add (.add (.lit 15) (.mul (.lit 3) (.var 0))) (.add (.lit 15) (.mul (.lit 3) (.var 0)))) rfl)


set_option maxHeartbeats 4000000 in
theorem d6_list (r : Nat) : apL (4 + 1 + 1) 1 (12 + 1 * r + 1) ++ [(4 + 1 + 1) * 1 + (39 + 3 * r), 66 + 6 * r]
    = APDoubleIrr.co6.map (ev r) := by
  show [1 + 0 * (12 + 1 * r + 1), 1 + 1 * (12 + 1 * r + 1), 1 + 2 * (12 + 1 * r + 1), 1 + 3 * (12 + 1 * r + 1), 1 + 4 * (12 + 1 * r + 1), 1 + 5 * (12 + 1 * r + 1), (4 + 1 + 1) * 1 + (39 + 3 * r), 66 + 6 * r] = [1 + 0 * r, 14 + 1 * r, 27 + 2 * r, 40 + 3 * r, 53 + 4 * r, 66 + 5 * r, 45 + 3 * r, 66 + 6 * r]
  rw [(show 1 + 0*(12 + 1*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 12) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(12 + 1*(r) + 1) = 14 + 1*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 12) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 14) (.mul (.lit 1) (.var 0))) rfl), (show 1 + 2*(12 + 1*(r) + 1) = 27 + 2*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 12) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 27) (.mul (.lit 2) (.var 0))) rfl), (show 1 + 3*(12 + 1*(r) + 1) = 40 + 3*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.add (.lit 12) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 40) (.mul (.lit 3) (.var 0))) rfl), (show 1 + 4*(12 + 1*(r) + 1) = 53 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 4) (.add (.add (.lit 12) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 53) (.mul (.lit 4) (.var 0))) rfl), (show 1 + 5*(12 + 1*(r) + 1) = 66 + 5*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 5) (.add (.add (.lit 12) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 66) (.mul (.lit 5) (.var 0))) rfl), (show (4 + 1 + 1)*1 + (39 + 3*(r)) = 45 + 3*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 39) (.mul (.lit 3) (.var 0)))) (.add (.lit 45) (.mul (.lit 3) (.var 0))) rfl)]

/-- **d = 6: balanced and irreducible.** -/
theorem d6_both (r : Nat) :
    bal (39 + 3 * r + (39 + 3 * r)) (APDoubleIrr.co6.map (ev r)) = true ∧
    indec (76 + 6 * r + 2) (APDoubleIrr.co6.map (ev r)) = true := by
  refine ⟨?_, APDoubleIrr.d6_indec r⟩
  rw [← d6_list r]
  exact ap_double_bal 4 (12 + 1 * r) (39 + 3 * r) 1 (66 + 6 * r)
    (show (4 + 1 + 1)*(12 + 1*(r) + 1) = 39 + 3*(r) + (39 + 3*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.add (.add (.lit 12) (.mul (.lit 1) (.var 0))) (.lit 1))) (.add (.add (.lit 39) (.mul (.lit 3) (.var 0))) (.add (.lit 39) (.mul (.lit 3) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (39 + 3*(r)) = (4 + 1 + 1)*1 + (1 + (32 + 3*(r))) from NatNorm.sound [r] (.add (.lit 39) (.mul (.lit 3) (.var 0))) (.add (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 32) (.mul (.lit 3) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (4 + 1 + 1)*1 + (4 + 1 + 1)*1 + (66 + 6*(r)) = 39 + 3*(r) + (39 + 3*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 66) (.mul (.lit 6) (.var 0)))) (.add (.add (.lit 39) (.mul (.lit 3) (.var 0))) (.add (.lit 39) (.mul (.lit 3) (.var 0)))) rfl)


set_option maxHeartbeats 4000000 in
theorem d8_list (r : Nat) : apL (6 + 1 + 1) 1 (15 + 1 * r + 1) ++ [(6 + 1 + 1) * 1 + (64 + 4 * r), 112 + 8 * r]
    = APDoubleIrr.co8.map (ev r) := by
  show [1 + 0 * (15 + 1 * r + 1), 1 + 1 * (15 + 1 * r + 1), 1 + 2 * (15 + 1 * r + 1), 1 + 3 * (15 + 1 * r + 1), 1 + 4 * (15 + 1 * r + 1), 1 + 5 * (15 + 1 * r + 1), 1 + 6 * (15 + 1 * r + 1), 1 + 7 * (15 + 1 * r + 1), (6 + 1 + 1) * 1 + (64 + 4 * r), 112 + 8 * r] = [1 + 0 * r, 17 + 1 * r, 33 + 2 * r, 49 + 3 * r, 65 + 4 * r, 81 + 5 * r, 97 + 6 * r, 113 + 7 * r, 72 + 4 * r, 112 + 8 * r]
  rw [(show 1 + 0*(15 + 1*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(15 + 1*(r) + 1) = 17 + 1*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 17) (.mul (.lit 1) (.var 0))) rfl), (show 1 + 2*(15 + 1*(r) + 1) = 33 + 2*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 33) (.mul (.lit 2) (.var 0))) rfl), (show 1 + 3*(15 + 1*(r) + 1) = 49 + 3*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 49) (.mul (.lit 3) (.var 0))) rfl), (show 1 + 4*(15 + 1*(r) + 1) = 65 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 4) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 65) (.mul (.lit 4) (.var 0))) rfl), (show 1 + 5*(15 + 1*(r) + 1) = 81 + 5*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 5) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 81) (.mul (.lit 5) (.var 0))) rfl), (show 1 + 6*(15 + 1*(r) + 1) = 97 + 6*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 6) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 97) (.mul (.lit 6) (.var 0))) rfl), (show 1 + 7*(15 + 1*(r) + 1) = 113 + 7*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 7) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 113) (.mul (.lit 7) (.var 0))) rfl), (show (6 + 1 + 1)*1 + (64 + 4*(r)) = 72 + 4*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 6) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 64) (.mul (.lit 4) (.var 0)))) (.add (.lit 72) (.mul (.lit 4) (.var 0))) rfl)]

/-- **d = 8: balanced and irreducible.** -/
theorem d8_both (r : Nat) :
    bal (64 + 4 * r + (64 + 4 * r)) (APDoubleIrr.co8.map (ev r)) = true ∧
    indec (126 + 8 * r + 2) (APDoubleIrr.co8.map (ev r)) = true := by
  refine ⟨?_, APDoubleIrr.d8_indec r⟩
  rw [← d8_list r]
  exact ap_double_bal 6 (15 + 1 * r) (64 + 4 * r) 1 (112 + 8 * r)
    (show (6 + 1 + 1)*(15 + 1*(r) + 1) = 64 + 4*(r) + (64 + 4*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 6) (.lit 1)) (.lit 1)) (.add (.add (.lit 15) (.mul (.lit 1) (.var 0))) (.lit 1))) (.add (.add (.lit 64) (.mul (.lit 4) (.var 0))) (.add (.lit 64) (.mul (.lit 4) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (64 + 4*(r)) = (6 + 1 + 1)*1 + (1 + (55 + 4*(r))) from NatNorm.sound [r] (.add (.lit 64) (.mul (.lit 4) (.var 0))) (.add (.mul (.add (.add (.lit 6) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 55) (.mul (.lit 4) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (6 + 1 + 1)*1 + (6 + 1 + 1)*1 + (112 + 8*(r)) = 64 + 4*(r) + (64 + 4*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 6) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 6) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 112) (.mul (.lit 8) (.var 0)))) (.add (.add (.lit 64) (.mul (.lit 4) (.var 0))) (.add (.lit 64) (.mul (.lit 4) (.var 0)))) rfl)

end APDoubleAll

#print axioms APDoubleAll.d3_both
#print axioms APDoubleAll.d6_both
#print axioms APDoubleAll.d8_both
