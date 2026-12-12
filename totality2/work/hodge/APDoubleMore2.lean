/-
  hodge/APDoubleMore2.lean — T41 cycle 298 (goal G41, Kamiak): the APDouble character (a = 1) is balanced and
  irreducible for d = 11 (q = 42 + 2r) and d = 12 (q = 24 + r), every r — t = 1 reflection over 8192 and 16384
  splittings (rfl, checked on Kamiak) and APDouble.ap_double_bal.
-/
import hodge.APDouble
import hodge.APPairIrrGen
import lib.Semi

namespace APDoubleMore2
open Indecomp APPairIrrGen APDouble


def co11 : List (Nat × Nat) := [(1, 0), (43, 2), (85, 4), (127, 6), (169, 8), (211, 10), (253, 12), (295, 14), (337, 16), (379, 18), (421, 20), (242, 11), (440, 22)]

set_option maxRecDepth 2000000 in
theorem co11_ok : co11.all (small 462 22) = true ∧ (splitsG co11).all (chkSplit 462 22) = true := ⟨rfl, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem d11_list (r : Nat) : apL (9 + 1 + 1) 1 (41 + 2 * r + 1) ++ [(9 + 1 + 1) * 1 + (231 + 11 * r), 440 + 22 * r]
    = co11.map (ev r) := by
  show [1 + 0 * (41 + 2 * r + 1), 1 + 1 * (41 + 2 * r + 1), 1 + 2 * (41 + 2 * r + 1), 1 + 3 * (41 + 2 * r + 1), 1 + 4 * (41 + 2 * r + 1), 1 + 5 * (41 + 2 * r + 1), 1 + 6 * (41 + 2 * r + 1), 1 + 7 * (41 + 2 * r + 1), 1 + 8 * (41 + 2 * r + 1), 1 + 9 * (41 + 2 * r + 1), 1 + 10 * (41 + 2 * r + 1), (9 + 1 + 1) * 1 + (231 + 11 * r), 440 + 22 * r] = [1 + 0 * r, 43 + 2 * r, 85 + 4 * r, 127 + 6 * r, 169 + 8 * r, 211 + 10 * r, 253 + 12 * r, 295 + 14 * r, 337 + 16 * r, 379 + 18 * r, 421 + 20 * r, 242 + 11 * r, 440 + 22 * r]
  rw [(show 1 + 0*(41 + 2*(r) + 1) = 1 + 0*(r) by lib_nat), (show 1 + 1*(41 + 2*(r) + 1) = 43 + 2*(r) by lib_nat), (show 1 + 2*(41 + 2*(r) + 1) = 85 + 4*(r) by lib_nat), (show 1 + 3*(41 + 2*(r) + 1) = 127 + 6*(r) by lib_nat), (show 1 + 4*(41 + 2*(r) + 1) = 169 + 8*(r) by lib_nat), (show 1 + 5*(41 + 2*(r) + 1) = 211 + 10*(r) by lib_nat), (show 1 + 6*(41 + 2*(r) + 1) = 253 + 12*(r) by lib_nat), (show 1 + 7*(41 + 2*(r) + 1) = 295 + 14*(r) by lib_nat), (show 1 + 8*(41 + 2*(r) + 1) = 337 + 16*(r) by lib_nat), (show 1 + 9*(41 + 2*(r) + 1) = 379 + 18*(r) by lib_nat), (show 1 + 10*(41 + 2*(r) + 1) = 421 + 20*(r) by lib_nat), (show (9 + 1 + 1)*1 + (231 + 11*(r)) = 242 + 11*(r) by lib_nat)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem d11_both (r : Nat) :
    bal (231 + 11 * r + (231 + 11 * r)) (co11.map (ev r)) = true ∧
    indec (460 + 22 * r + 2) (co11.map (ev r)) = true := by
  refine ⟨?_, indec_lin _ 462 22 r (show 462 + 22*(r) = 460 + 22*(r) + 2 by lib_nat) co11 co11_ok.1 co11_ok.2⟩
  rw [← d11_list r]
  exact ap_double_bal 9 (41 + 2 * r) (231 + 11 * r) 1 (440 + 22 * r)
    (show (9 + 1 + 1)*(41 + 2*(r) + 1) = 231 + 11*(r) + (231 + 11*(r)) by lib_nat)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (231 + 11*(r)) = (9 + 1 + 1)*1 + (1 + (219 + 11*(r))) by lib_nat)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (9 + 1 + 1)*1 + (9 + 1 + 1)*1 + (440 + 22*(r)) = 231 + 11*(r) + (231 + 11*(r)) by lib_nat)


def co12 : List (Nat × Nat) := [(1, 0), (25, 1), (49, 2), (73, 3), (97, 4), (121, 5), (145, 6), (169, 7), (193, 8), (217, 9), (241, 10), (265, 11), (156, 6), (264, 12)]

set_option maxRecDepth 2000000 in
theorem co12_ok : co12.all (small 288 12) = true ∧ (splitsG co12).all (chkSplit 288 12) = true := ⟨rfl, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem d12_list (r : Nat) : apL (10 + 1 + 1) 1 (23 + 1 * r + 1) ++ [(10 + 1 + 1) * 1 + (144 + 6 * r), 264 + 12 * r]
    = co12.map (ev r) := by
  show [1 + 0 * (23 + 1 * r + 1), 1 + 1 * (23 + 1 * r + 1), 1 + 2 * (23 + 1 * r + 1), 1 + 3 * (23 + 1 * r + 1), 1 + 4 * (23 + 1 * r + 1), 1 + 5 * (23 + 1 * r + 1), 1 + 6 * (23 + 1 * r + 1), 1 + 7 * (23 + 1 * r + 1), 1 + 8 * (23 + 1 * r + 1), 1 + 9 * (23 + 1 * r + 1), 1 + 10 * (23 + 1 * r + 1), 1 + 11 * (23 + 1 * r + 1), (10 + 1 + 1) * 1 + (144 + 6 * r), 264 + 12 * r] = [1 + 0 * r, 25 + 1 * r, 49 + 2 * r, 73 + 3 * r, 97 + 4 * r, 121 + 5 * r, 145 + 6 * r, 169 + 7 * r, 193 + 8 * r, 217 + 9 * r, 241 + 10 * r, 265 + 11 * r, 156 + 6 * r, 264 + 12 * r]
  rw [(show 1 + 0*(23 + 1*(r) + 1) = 1 + 0*(r) by lib_nat), (show 1 + 1*(23 + 1*(r) + 1) = 25 + 1*(r) by lib_nat), (show 1 + 2*(23 + 1*(r) + 1) = 49 + 2*(r) by lib_nat), (show 1 + 3*(23 + 1*(r) + 1) = 73 + 3*(r) by lib_nat), (show 1 + 4*(23 + 1*(r) + 1) = 97 + 4*(r) by lib_nat), (show 1 + 5*(23 + 1*(r) + 1) = 121 + 5*(r) by lib_nat), (show 1 + 6*(23 + 1*(r) + 1) = 145 + 6*(r) by lib_nat), (show 1 + 7*(23 + 1*(r) + 1) = 169 + 7*(r) by lib_nat), (show 1 + 8*(23 + 1*(r) + 1) = 193 + 8*(r) by lib_nat), (show 1 + 9*(23 + 1*(r) + 1) = 217 + 9*(r) by lib_nat), (show 1 + 10*(23 + 1*(r) + 1) = 241 + 10*(r) by lib_nat), (show 1 + 11*(23 + 1*(r) + 1) = 265 + 11*(r) by lib_nat), (show (10 + 1 + 1)*1 + (144 + 6*(r)) = 156 + 6*(r) by lib_nat)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem d12_both (r : Nat) :
    bal (144 + 6 * r + (144 + 6 * r)) (co12.map (ev r)) = true ∧
    indec (286 + 12 * r + 2) (co12.map (ev r)) = true := by
  refine ⟨?_, indec_lin _ 288 12 r (show 288 + 12*(r) = 286 + 12*(r) + 2 by lib_nat) co12 co12_ok.1 co12_ok.2⟩
  rw [← d12_list r]
  exact ap_double_bal 10 (23 + 1 * r) (144 + 6 * r) 1 (264 + 12 * r)
    (show (10 + 1 + 1)*(23 + 1*(r) + 1) = 144 + 6*(r) + (144 + 6*(r)) by lib_nat)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (144 + 6*(r)) = (10 + 1 + 1)*1 + (1 + (131 + 6*(r))) by lib_nat)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (10 + 1 + 1)*1 + (10 + 1 + 1)*1 + (264 + 12*(r)) = 144 + 6*(r) + (144 + 6*(r)) by lib_nat)

end APDoubleMore2

#print axioms APDoubleMore2.d11_both
#print axioms APDoubleMore2.d12_both
