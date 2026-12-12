/-
  hodge/APDoubleGenA2.lean — T41 cycle 292 (goal G35, Kamiak part): the APDouble character is balanced and irreducible for every
  start a ≥ 1, d = 7, 8 (d = 9, 10: kernel timeout on the list matching), q = q₀a + q₁r: with every entry homogeneous in (a, r) the coefficient lists of
  APDoubleIrr/APDoubleMore serve unchanged (APPairIrrGen2.indec_lin2), and APDouble.ap_double_bal gives the balance.
-/
import hodge.APDoubleAll
import hodge.APDoubleMore
import hodge.APPairIrrGen2
import lib.Semi

namespace APDoubleGenA2
open Indecomp APPairIrrGen APPairIrrGen2 APDouble


set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem d7_list (k r : Nat) : apL (5 + 1 + 1) (k + 1) (26 * k + 2 * r + 25 + 1) ++ [(5 + 1 + 1) * (k + 1) + (91 * (k + 1) + 7 * r), 168 * (k + 1) + 14 * r]
    = APDoubleMore.co7.map (ev2 (k + 1) r) := by
  show [(k + 1) + 0 * (26 * k + 2 * r + 25 + 1), (k + 1) + 1 * (26 * k + 2 * r + 25 + 1), (k + 1) + 2 * (26 * k + 2 * r + 25 + 1), (k + 1) + 3 * (26 * k + 2 * r + 25 + 1), (k + 1) + 4 * (26 * k + 2 * r + 25 + 1), (k + 1) + 5 * (26 * k + 2 * r + 25 + 1), (k + 1) + 6 * (26 * k + 2 * r + 25 + 1), (5 + 1 + 1) * (k + 1) + (91 * (k + 1) + 7 * r), 168 * (k + 1) + 14 * r] = [1 * (k + 1) + 0 * r, 27 * (k + 1) + 2 * r, 53 * (k + 1) + 4 * r, 79 * (k + 1) + 6 * r, 105 * (k + 1) + 8 * r, 131 * (k + 1) + 10 * r, 157 * (k + 1) + 12 * r, 98 * (k + 1) + 7 * r, 168 * (k + 1) + 14 * r]
  rw [(show ((k) + 1) + 0*(26*(k) + 2*(r) + 25 + 1) = 1*((k) + 1) + 0*(r) by lib_nat), (show ((k) + 1) + 1*(26*(k) + 2*(r) + 25 + 1) = 27*((k) + 1) + 2*(r) by lib_nat), (show ((k) + 1) + 2*(26*(k) + 2*(r) + 25 + 1) = 53*((k) + 1) + 4*(r) by lib_nat), (show ((k) + 1) + 3*(26*(k) + 2*(r) + 25 + 1) = 79*((k) + 1) + 6*(r) by lib_nat), (show ((k) + 1) + 4*(26*(k) + 2*(r) + 25 + 1) = 105*((k) + 1) + 8*(r) by lib_nat), (show ((k) + 1) + 5*(26*(k) + 2*(r) + 25 + 1) = 131*((k) + 1) + 10*(r) by lib_nat), (show ((k) + 1) + 6*(26*(k) + 2*(r) + 25 + 1) = 157*((k) + 1) + 12*(r) by lib_nat), (show (5 + 1 + 1)*((k) + 1) + (91*((k) + 1) + 7*(r)) = 98*((k) + 1) + 7*(r) by lib_nat)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- **d = 7, start a = k + 1, q = 26a + 2r: balanced and irreducible.** -/
theorem d7_both (k r : Nat) :
    bal ((91 * (k + 1) + 7 * r) + (91 * (k + 1) + 7 * r)) (APDoubleMore.co7.map (ev2 (k + 1) r)) = true ∧
    indec (182 * k + 14 * r + 180 + 2) (APDoubleMore.co7.map (ev2 (k + 1) r)) = true := by
  refine ⟨?_, indec_lin2 _ 182 14 (k + 1) r (Nat.succ_pos k)
    (show 182*((k) + 1) + 14*(r) = 182*(k) + 14*(r) + 180 + 2 by lib_nat) APDoubleMore.co7 APDoubleMore.co7_ok.1 APDoubleMore.co7_ok.2⟩
  rw [← d7_list k r]
  exact ap_double_bal 5 (26 * k + 2 * r + 25) (91 * (k + 1) + 7 * r) (k + 1) (168 * (k + 1) + 14 * r)
    (show (5 + 1 + 1)*(26*(k) + 2*(r) + 25 + 1) = 91*((k) + 1) + 7*(r) + (91*((k) + 1) + 7*(r)) by lib_nat)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (by rw [(show (5 + 1 + 1)*((k) + 1) = 1 + (6 + 7*(k)) by lib_nat)]; exact Nat.le_add_right 1 _))
    (by rw [(show 91*((k) + 1) + 7*(r) = (5 + 1 + 1)*((k) + 1) + (1 + (83 + 84*(k) + 7*(r))) by lib_nat)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (5 + 1 + 1)*((k) + 1) + (5 + 1 + 1)*((k) + 1) + (168*((k) + 1) + 14*(r)) = 91*((k) + 1) + 7*(r) + (91*((k) + 1) + 7*(r)) by lib_nat)


set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem d8_list (k r : Nat) : apL (6 + 1 + 1) (k + 1) (16 * k + 1 * r + 15 + 1) ++ [(6 + 1 + 1) * (k + 1) + (64 * (k + 1) + 4 * r), 112 * (k + 1) + 8 * r]
    = APDoubleIrr.co8.map (ev2 (k + 1) r) := by
  show [(k + 1) + 0 * (16 * k + 1 * r + 15 + 1), (k + 1) + 1 * (16 * k + 1 * r + 15 + 1), (k + 1) + 2 * (16 * k + 1 * r + 15 + 1), (k + 1) + 3 * (16 * k + 1 * r + 15 + 1), (k + 1) + 4 * (16 * k + 1 * r + 15 + 1), (k + 1) + 5 * (16 * k + 1 * r + 15 + 1), (k + 1) + 6 * (16 * k + 1 * r + 15 + 1), (k + 1) + 7 * (16 * k + 1 * r + 15 + 1), (6 + 1 + 1) * (k + 1) + (64 * (k + 1) + 4 * r), 112 * (k + 1) + 8 * r] = [1 * (k + 1) + 0 * r, 17 * (k + 1) + 1 * r, 33 * (k + 1) + 2 * r, 49 * (k + 1) + 3 * r, 65 * (k + 1) + 4 * r, 81 * (k + 1) + 5 * r, 97 * (k + 1) + 6 * r, 113 * (k + 1) + 7 * r, 72 * (k + 1) + 4 * r, 112 * (k + 1) + 8 * r]
  rw [(show ((k) + 1) + 0*(16*(k) + 1*(r) + 15 + 1) = 1*((k) + 1) + 0*(r) by lib_nat), (show ((k) + 1) + 1*(16*(k) + 1*(r) + 15 + 1) = 17*((k) + 1) + 1*(r) by lib_nat), (show ((k) + 1) + 2*(16*(k) + 1*(r) + 15 + 1) = 33*((k) + 1) + 2*(r) by lib_nat), (show ((k) + 1) + 3*(16*(k) + 1*(r) + 15 + 1) = 49*((k) + 1) + 3*(r) by lib_nat), (show ((k) + 1) + 4*(16*(k) + 1*(r) + 15 + 1) = 65*((k) + 1) + 4*(r) by lib_nat), (show ((k) + 1) + 5*(16*(k) + 1*(r) + 15 + 1) = 81*((k) + 1) + 5*(r) by lib_nat), (show ((k) + 1) + 6*(16*(k) + 1*(r) + 15 + 1) = 97*((k) + 1) + 6*(r) by lib_nat), (show ((k) + 1) + 7*(16*(k) + 1*(r) + 15 + 1) = 113*((k) + 1) + 7*(r) by lib_nat), (show (6 + 1 + 1)*((k) + 1) + (64*((k) + 1) + 4*(r)) = 72*((k) + 1) + 4*(r) by lib_nat)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
/-- **d = 8, start a = k + 1, q = 16a + 1r: balanced and irreducible.** -/
theorem d8_both (k r : Nat) :
    bal ((64 * (k + 1) + 4 * r) + (64 * (k + 1) + 4 * r)) (APDoubleIrr.co8.map (ev2 (k + 1) r)) = true ∧
    indec (128 * k + 8 * r + 126 + 2) (APDoubleIrr.co8.map (ev2 (k + 1) r)) = true := by
  refine ⟨?_, indec_lin2 _ 128 8 (k + 1) r (Nat.succ_pos k)
    (show 128*((k) + 1) + 8*(r) = 128*(k) + 8*(r) + 126 + 2 by lib_nat) APDoubleIrr.co8 APDoubleIrr.co8_ok.1 APDoubleIrr.co8_ok.2⟩
  rw [← d8_list k r]
  exact ap_double_bal 6 (16 * k + 1 * r + 15) (64 * (k + 1) + 4 * r) (k + 1) (112 * (k + 1) + 8 * r)
    (show (6 + 1 + 1)*(16*(k) + 1*(r) + 15 + 1) = 64*((k) + 1) + 4*(r) + (64*((k) + 1) + 4*(r)) by lib_nat)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (by rw [(show (6 + 1 + 1)*((k) + 1) = 1 + (7 + 8*(k)) by lib_nat)]; exact Nat.le_add_right 1 _))
    (by rw [(show 64*((k) + 1) + 4*(r) = (6 + 1 + 1)*((k) + 1) + (1 + (55 + 56*(k) + 4*(r))) by lib_nat)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (6 + 1 + 1)*((k) + 1) + (6 + 1 + 1)*((k) + 1) + (112*((k) + 1) + 8*(r)) = 64*((k) + 1) + 4*(r) + (64*((k) + 1) + 4*(r)) by lib_nat)



end APDoubleGenA2
#print axioms APDoubleGenA2.d7_both
#print axioms APDoubleGenA2.d8_both
