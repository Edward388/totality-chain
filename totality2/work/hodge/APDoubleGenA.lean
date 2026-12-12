/-
  hodge/APDoubleGenA.lean — T41 cycle 292 (goal G35): the APDouble character is balanced and irreducible for every
  start a ≥ 1, d = 2, 3, 6 here (7, 8: APDoubleGenA2, Kamiak), q = q₀a + q₁r: with every entry homogeneous in (a, r) the coefficient lists of
  APDoubleIrr/APDoubleMore serve unchanged (APPairIrrGen2.indec_lin2), and APDouble.ap_double_bal gives the balance.
-/
import hodge.APDoubleAll
import hodge.APDoubleMore
import hodge.APPairIrrGen2
import hodge.APDouble2
import lib.Semi

namespace APDoubleGenA
open Indecomp APPairIrrGen APPairIrrGen2 APDouble


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem d3_list (k r : Nat) : apL (1 + 1 + 1) (k + 1) (10 * k + 2 * r + 9 + 1) ++ [(1 + 1 + 1) * (k + 1) + (15 * (k + 1) + 3 * r), 24 * (k + 1) + 6 * r]
    = APDoubleIrr.co3.map (ev2 (k + 1) r) := by
  show [(k + 1) + 0 * (10 * k + 2 * r + 9 + 1), (k + 1) + 1 * (10 * k + 2 * r + 9 + 1), (k + 1) + 2 * (10 * k + 2 * r + 9 + 1), (1 + 1 + 1) * (k + 1) + (15 * (k + 1) + 3 * r), 24 * (k + 1) + 6 * r] = [1 * (k + 1) + 0 * r, 11 * (k + 1) + 2 * r, 21 * (k + 1) + 4 * r, 18 * (k + 1) + 3 * r, 24 * (k + 1) + 6 * r]
  rw [(show ((k) + 1) + 0*(10*(k) + 2*(r) + 9 + 1) = 1*((k) + 1) + 0*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 0) (.add (.add (.add (.mul (.lit 10) (.var 0)) (.mul (.lit 2) (.var 1))) (.lit 9)) (.lit 1)))) (.add (.mul (.lit 1) (.add (.var 0) (.lit 1))) (.mul (.lit 0) (.var 1))) rfl), (show ((k) + 1) + 1*(10*(k) + 2*(r) + 9 + 1) = 11*((k) + 1) + 2*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 1) (.add (.add (.add (.mul (.lit 10) (.var 0)) (.mul (.lit 2) (.var 1))) (.lit 9)) (.lit 1)))) (.add (.mul (.lit 11) (.add (.var 0) (.lit 1))) (.mul (.lit 2) (.var 1))) rfl), (show ((k) + 1) + 2*(10*(k) + 2*(r) + 9 + 1) = 21*((k) + 1) + 4*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 2) (.add (.add (.add (.mul (.lit 10) (.var 0)) (.mul (.lit 2) (.var 1))) (.lit 9)) (.lit 1)))) (.add (.mul (.lit 21) (.add (.var 0) (.lit 1))) (.mul (.lit 4) (.var 1))) rfl), (show (1 + 1 + 1)*((k) + 1) + (15*((k) + 1) + 3*(r)) = 18*((k) + 1) + 3*(r) from NatNorm.sound [k, r] (.add (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.add (.mul (.lit 15) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1)))) (.add (.mul (.lit 18) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) rfl)]

set_option maxRecDepth 200000 in
/-- **d = 3, start a = k + 1, q = 10a + 2r: balanced and irreducible.** -/
theorem d3_both (k r : Nat) :
    bal ((15 * (k + 1) + 3 * r) + (15 * (k + 1) + 3 * r)) (APDoubleIrr.co3.map (ev2 (k + 1) r)) = true ∧
    indec (30 * k + 6 * r + 28 + 2) (APDoubleIrr.co3.map (ev2 (k + 1) r)) = true := by
  refine ⟨?_, indec_lin2 _ 30 6 (k + 1) r (Nat.succ_pos k)
    (show 30*((k) + 1) + 6*(r) = 30*(k) + 6*(r) + 28 + 2 from NatNorm.sound [k, r] (.add (.mul (.lit 30) (.add (.var 0) (.lit 1))) (.mul (.lit 6) (.var 1))) (.add (.add (.add (.mul (.lit 30) (.var 0)) (.mul (.lit 6) (.var 1))) (.lit 28)) (.lit 2)) rfl) APDoubleIrr.co3 APDoubleIrr.co3_ok.1 APDoubleIrr.co3_ok.2⟩
  rw [← d3_list k r]
  exact ap_double_bal 1 (10 * k + 2 * r + 9) (15 * (k + 1) + 3 * r) (k + 1) (24 * (k + 1) + 6 * r)
    (show (1 + 1 + 1)*(10*(k) + 2*(r) + 9 + 1) = 15*((k) + 1) + 3*(r) + (15*((k) + 1) + 3*(r)) from NatNorm.sound [k, r] (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.add (.add (.add (.mul (.lit 10) (.var 0)) (.mul (.lit 2) (.var 1))) (.lit 9)) (.lit 1))) (.add (.add (.mul (.lit 15) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) (.add (.mul (.lit 15) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (by rw [(show (1 + 1 + 1)*((k) + 1) = 1 + (2 + 3*(k)) from NatNorm.sound [k] (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.add (.lit 1) (.add (.lit 2) (.mul (.lit 3) (.var 0)))) rfl)]; exact Nat.le_add_right 1 _))
    (by rw [(show 15*((k) + 1) + 3*(r) = (1 + 1 + 1)*((k) + 1) + (1 + (11 + 12*(k) + 3*(r))) from NatNorm.sound [k, r] (.add (.mul (.lit 15) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) (.add (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.add (.lit 1) (.add (.add (.lit 11) (.mul (.lit 12) (.var 0))) (.mul (.lit 3) (.var 1))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (1 + 1 + 1)*((k) + 1) + (1 + 1 + 1)*((k) + 1) + (24*((k) + 1) + 6*(r)) = 15*((k) + 1) + 3*(r) + (15*((k) + 1) + 3*(r)) from NatNorm.sound [k, r] (.add (.add (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.mul (.add (.add (.lit 1) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1)))) (.add (.mul (.lit 24) (.add (.var 0) (.lit 1))) (.mul (.lit 6) (.var 1)))) (.add (.add (.mul (.lit 15) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) (.add (.mul (.lit 15) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1)))) rfl)


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem d6_list (k r : Nat) : apL (4 + 1 + 1) (k + 1) (13 * k + 1 * r + 12 + 1) ++ [(4 + 1 + 1) * (k + 1) + (39 * (k + 1) + 3 * r), 66 * (k + 1) + 6 * r]
    = APDoubleIrr.co6.map (ev2 (k + 1) r) := by
  show [(k + 1) + 0 * (13 * k + 1 * r + 12 + 1), (k + 1) + 1 * (13 * k + 1 * r + 12 + 1), (k + 1) + 2 * (13 * k + 1 * r + 12 + 1), (k + 1) + 3 * (13 * k + 1 * r + 12 + 1), (k + 1) + 4 * (13 * k + 1 * r + 12 + 1), (k + 1) + 5 * (13 * k + 1 * r + 12 + 1), (4 + 1 + 1) * (k + 1) + (39 * (k + 1) + 3 * r), 66 * (k + 1) + 6 * r] = [1 * (k + 1) + 0 * r, 14 * (k + 1) + 1 * r, 27 * (k + 1) + 2 * r, 40 * (k + 1) + 3 * r, 53 * (k + 1) + 4 * r, 66 * (k + 1) + 5 * r, 45 * (k + 1) + 3 * r, 66 * (k + 1) + 6 * r]
  rw [(show ((k) + 1) + 0*(13*(k) + 1*(r) + 12 + 1) = 1*((k) + 1) + 0*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 0) (.add (.add (.add (.mul (.lit 13) (.var 0)) (.mul (.lit 1) (.var 1))) (.lit 12)) (.lit 1)))) (.add (.mul (.lit 1) (.add (.var 0) (.lit 1))) (.mul (.lit 0) (.var 1))) rfl), (show ((k) + 1) + 1*(13*(k) + 1*(r) + 12 + 1) = 14*((k) + 1) + 1*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 1) (.add (.add (.add (.mul (.lit 13) (.var 0)) (.mul (.lit 1) (.var 1))) (.lit 12)) (.lit 1)))) (.add (.mul (.lit 14) (.add (.var 0) (.lit 1))) (.mul (.lit 1) (.var 1))) rfl), (show ((k) + 1) + 2*(13*(k) + 1*(r) + 12 + 1) = 27*((k) + 1) + 2*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 2) (.add (.add (.add (.mul (.lit 13) (.var 0)) (.mul (.lit 1) (.var 1))) (.lit 12)) (.lit 1)))) (.add (.mul (.lit 27) (.add (.var 0) (.lit 1))) (.mul (.lit 2) (.var 1))) rfl), (show ((k) + 1) + 3*(13*(k) + 1*(r) + 12 + 1) = 40*((k) + 1) + 3*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 3) (.add (.add (.add (.mul (.lit 13) (.var 0)) (.mul (.lit 1) (.var 1))) (.lit 12)) (.lit 1)))) (.add (.mul (.lit 40) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) rfl), (show ((k) + 1) + 4*(13*(k) + 1*(r) + 12 + 1) = 53*((k) + 1) + 4*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 4) (.add (.add (.add (.mul (.lit 13) (.var 0)) (.mul (.lit 1) (.var 1))) (.lit 12)) (.lit 1)))) (.add (.mul (.lit 53) (.add (.var 0) (.lit 1))) (.mul (.lit 4) (.var 1))) rfl), (show ((k) + 1) + 5*(13*(k) + 1*(r) + 12 + 1) = 66*((k) + 1) + 5*(r) from NatNorm.sound [k, r] (.add (.add (.var 0) (.lit 1)) (.mul (.lit 5) (.add (.add (.add (.mul (.lit 13) (.var 0)) (.mul (.lit 1) (.var 1))) (.lit 12)) (.lit 1)))) (.add (.mul (.lit 66) (.add (.var 0) (.lit 1))) (.mul (.lit 5) (.var 1))) rfl), (show (4 + 1 + 1)*((k) + 1) + (39*((k) + 1) + 3*(r)) = 45*((k) + 1) + 3*(r) from NatNorm.sound [k, r] (.add (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.add (.mul (.lit 39) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1)))) (.add (.mul (.lit 45) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) rfl)]

set_option maxRecDepth 200000 in
/-- **d = 6, start a = k + 1, q = 13a + 1r: balanced and irreducible.** -/
theorem d6_both (k r : Nat) :
    bal ((39 * (k + 1) + 3 * r) + (39 * (k + 1) + 3 * r)) (APDoubleIrr.co6.map (ev2 (k + 1) r)) = true ∧
    indec (78 * k + 6 * r + 76 + 2) (APDoubleIrr.co6.map (ev2 (k + 1) r)) = true := by
  refine ⟨?_, indec_lin2 _ 78 6 (k + 1) r (Nat.succ_pos k)
    (show 78*((k) + 1) + 6*(r) = 78*(k) + 6*(r) + 76 + 2 from NatNorm.sound [k, r] (.add (.mul (.lit 78) (.add (.var 0) (.lit 1))) (.mul (.lit 6) (.var 1))) (.add (.add (.add (.mul (.lit 78) (.var 0)) (.mul (.lit 6) (.var 1))) (.lit 76)) (.lit 2)) rfl) APDoubleIrr.co6 APDoubleIrr.co6_ok.1 APDoubleIrr.co6_ok.2⟩
  rw [← d6_list k r]
  exact ap_double_bal 4 (13 * k + 1 * r + 12) (39 * (k + 1) + 3 * r) (k + 1) (66 * (k + 1) + 6 * r)
    (show (4 + 1 + 1)*(13*(k) + 1*(r) + 12 + 1) = 39*((k) + 1) + 3*(r) + (39*((k) + 1) + 3*(r)) from NatNorm.sound [k, r] (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.add (.add (.add (.mul (.lit 13) (.var 0)) (.mul (.lit 1) (.var 1))) (.lit 12)) (.lit 1))) (.add (.add (.mul (.lit 39) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) (.add (.mul (.lit 39) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (by rw [(show (4 + 1 + 1)*((k) + 1) = 1 + (5 + 6*(k)) from NatNorm.sound [k] (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.add (.lit 1) (.add (.lit 5) (.mul (.lit 6) (.var 0)))) rfl)]; exact Nat.le_add_right 1 _))
    (by rw [(show 39*((k) + 1) + 3*(r) = (4 + 1 + 1)*((k) + 1) + (1 + (32 + 33*(k) + 3*(r))) from NatNorm.sound [k, r] (.add (.mul (.lit 39) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) (.add (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.add (.lit 1) (.add (.add (.lit 32) (.mul (.lit 33) (.var 0))) (.mul (.lit 3) (.var 1))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (4 + 1 + 1)*((k) + 1) + (4 + 1 + 1)*((k) + 1) + (66*((k) + 1) + 6*(r)) = 39*((k) + 1) + 3*(r) + (39*((k) + 1) + 3*(r)) from NatNorm.sound [k, r] (.add (.add (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1))) (.mul (.add (.add (.lit 4) (.lit 1)) (.lit 1)) (.add (.var 0) (.lit 1)))) (.add (.mul (.lit 66) (.add (.var 0) (.lit 1))) (.mul (.lit 6) (.var 1)))) (.add (.add (.mul (.lit 39) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1))) (.add (.mul (.lit 39) (.add (.var 0) (.lit 1))) (.mul (.lit 3) (.var 1)))) rfl)


/-- **d = 2, start a = k + 1, h = 5a + r: balanced and irreducible.** -/
theorem d2_both (k r : Nat) :
    bal ((5 * (k + 1) + r) + (5 * (k + 1) + r)) (APDouble2.co2.map (ev2 (k + 1) r)) = true ∧
    indec (10 * k + 2 * r + 8 + 2) (APDouble2.co2.map (ev2 (k + 1) r)) = true := by
  refine ⟨?_, indec_lin2 _ 10 2 (k + 1) r (Nat.succ_pos k) (by lib_nat) APDouble2.co2
    APDouble2.co2_ok.1 APDouble2.co2_ok.2⟩
  have hl : apL (0 + 1 + 1) (k + 1) (5 * k + r + 4 + 1) ++ [(0 + 1 + 1) * (k + 1) + (5 * (k + 1) + r), 6 * (k + 1) + 2 * r]
      = APDouble2.co2.map (ev2 (k + 1) r) := by
    show [(k + 1) + 0 * (5 * k + r + 4 + 1), (k + 1) + 1 * (5 * k + r + 4 + 1),
        (0 + 1 + 1) * (k + 1) + (5 * (k + 1) + r), 6 * (k + 1) + 2 * r]
      = [1 * (k + 1) + 0 * r, 6 * (k + 1) + 1 * r, 7 * (k + 1) + 1 * r, 6 * (k + 1) + 2 * r]
    rw [show (k + 1) + 0 * (5 * k + r + 4 + 1) = 1 * (k + 1) + 0 * r by lib_nat,
      show (k + 1) + 1 * (5 * k + r + 4 + 1) = 6 * (k + 1) + 1 * r by lib_nat,
      show (0 + 1 + 1) * (k + 1) + (5 * (k + 1) + r) = 7 * (k + 1) + 1 * r by lib_nat]
  rw [← hl]
  exact ap_double_bal 0 (5 * k + r + 4) (5 * (k + 1) + r) (k + 1) (6 * (k + 1) + 2 * r) (by lib_nat)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (by rw [show (0 + 1 + 1) * (k + 1) = 1 + (1 + 2 * k) by lib_nat]; exact Nat.le_add_right 1 _))
    (by rw [show 5 * (k + 1) + r = (0 + 1 + 1) * (k + 1) + (1 + (2 + 3 * k + r)) by lib_nat]
        exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (by lib_nat)

end APDoubleGenA
#print axioms APDoubleGenA.d3_both
#print axioms APDoubleGenA.d6_both
#print axioms APDoubleGenA.d2_both
