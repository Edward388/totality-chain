/-
  hodge/APDoubleMore.lean — T41 cycle 291 (goal G34): the APDouble character (a = 1) is balanced and irreducible for
  d = 7 (q = 26 + 2r), d = 9 (q = 34 + 2r), d = 10 (q = 20 + r), every r — the t = 1 reflection test of APPairIrrGen
  (rfl over all splittings) and APDouble.ap_double_bal.
-/
import hodge.APDouble
import hodge.APPairIrrGen

namespace APDoubleMore
open Indecomp APPairIrrGen APDouble


def co7 : List (Nat × Nat) := [(1, 0), (27, 2), (53, 4), (79, 6), (105, 8), (131, 10), (157, 12), (98, 7), (168, 14)]

set_option maxRecDepth 200000 in
theorem co7_ok : co7.all (small 182 14) = true ∧ (splitsG co7).all (chkSplit 182 14) = true := ⟨rfl, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem d7_list (r : Nat) : apL (5 + 1 + 1) 1 (25 + 2 * r + 1) ++ [(5 + 1 + 1) * 1 + (91 + 7 * r), 168 + 14 * r]
    = co7.map (ev r) := by
  show [1 + 0 * (25 + 2 * r + 1), 1 + 1 * (25 + 2 * r + 1), 1 + 2 * (25 + 2 * r + 1), 1 + 3 * (25 + 2 * r + 1), 1 + 4 * (25 + 2 * r + 1), 1 + 5 * (25 + 2 * r + 1), 1 + 6 * (25 + 2 * r + 1), (5 + 1 + 1) * 1 + (91 + 7 * r), 168 + 14 * r] = [1 + 0 * r, 27 + 2 * r, 53 + 4 * r, 79 + 6 * r, 105 + 8 * r, 131 + 10 * r, 157 + 12 * r, 98 + 7 * r, 168 + 14 * r]
  rw [(show 1 + 0*(25 + 2*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(25 + 2*(r) + 1) = 27 + 2*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 27) (.mul (.lit 2) (.var 0))) rfl), (show 1 + 2*(25 + 2*(r) + 1) = 53 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 53) (.mul (.lit 4) (.var 0))) rfl), (show 1 + 3*(25 + 2*(r) + 1) = 79 + 6*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 79) (.mul (.lit 6) (.var 0))) rfl), (show 1 + 4*(25 + 2*(r) + 1) = 105 + 8*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 4) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 105) (.mul (.lit 8) (.var 0))) rfl), (show 1 + 5*(25 + 2*(r) + 1) = 131 + 10*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 5) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 131) (.mul (.lit 10) (.var 0))) rfl), (show 1 + 6*(25 + 2*(r) + 1) = 157 + 12*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 6) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 157) (.mul (.lit 12) (.var 0))) rfl), (show (5 + 1 + 1)*1 + (91 + 7*(r)) = 98 + 7*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 5) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 91) (.mul (.lit 7) (.var 0)))) (.add (.lit 98) (.mul (.lit 7) (.var 0))) rfl)]

set_option maxRecDepth 200000 in
/-- **d = 7: balanced and irreducible.** -/
theorem d7_both (r : Nat) :
    bal (91 + 7 * r + (91 + 7 * r)) (co7.map (ev r)) = true ∧
    indec (180 + 14 * r + 2) (co7.map (ev r)) = true := by
  refine ⟨?_, indec_lin _ 182 14 r (show 182 + 14*(r) = 180 + 14*(r) + 2 from NatNorm.sound [r] (.add (.lit 182) (.mul (.lit 14) (.var 0))) (.add (.add (.lit 180) (.mul (.lit 14) (.var 0))) (.lit 2)) rfl) co7 co7_ok.1 co7_ok.2⟩
  rw [← d7_list r]
  exact ap_double_bal 5 (25 + 2 * r) (91 + 7 * r) 1 (168 + 14 * r)
    (show (5 + 1 + 1)*(25 + 2*(r) + 1) = 91 + 7*(r) + (91 + 7*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 5) (.lit 1)) (.lit 1)) (.add (.add (.lit 25) (.mul (.lit 2) (.var 0))) (.lit 1))) (.add (.add (.lit 91) (.mul (.lit 7) (.var 0))) (.add (.lit 91) (.mul (.lit 7) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (91 + 7*(r)) = (5 + 1 + 1)*1 + (1 + (83 + 7*(r))) from NatNorm.sound [r] (.add (.lit 91) (.mul (.lit 7) (.var 0))) (.add (.mul (.add (.add (.lit 5) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 83) (.mul (.lit 7) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (5 + 1 + 1)*1 + (5 + 1 + 1)*1 + (168 + 14*(r)) = 91 + 7*(r) + (91 + 7*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 5) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 5) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 168) (.mul (.lit 14) (.var 0)))) (.add (.add (.lit 91) (.mul (.lit 7) (.var 0))) (.add (.lit 91) (.mul (.lit 7) (.var 0)))) rfl)


def co9 : List (Nat × Nat) := [(1, 0), (35, 2), (69, 4), (103, 6), (137, 8), (171, 10), (205, 12), (239, 14), (273, 16), (162, 9), (288, 18)]

set_option maxRecDepth 200000 in
theorem co9_ok : co9.all (small 306 18) = true ∧ (splitsG co9).all (chkSplit 306 18) = true := ⟨rfl, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem d9_list (r : Nat) : apL (7 + 1 + 1) 1 (33 + 2 * r + 1) ++ [(7 + 1 + 1) * 1 + (153 + 9 * r), 288 + 18 * r]
    = co9.map (ev r) := by
  show [1 + 0 * (33 + 2 * r + 1), 1 + 1 * (33 + 2 * r + 1), 1 + 2 * (33 + 2 * r + 1), 1 + 3 * (33 + 2 * r + 1), 1 + 4 * (33 + 2 * r + 1), 1 + 5 * (33 + 2 * r + 1), 1 + 6 * (33 + 2 * r + 1), 1 + 7 * (33 + 2 * r + 1), 1 + 8 * (33 + 2 * r + 1), (7 + 1 + 1) * 1 + (153 + 9 * r), 288 + 18 * r] = [1 + 0 * r, 35 + 2 * r, 69 + 4 * r, 103 + 6 * r, 137 + 8 * r, 171 + 10 * r, 205 + 12 * r, 239 + 14 * r, 273 + 16 * r, 162 + 9 * r, 288 + 18 * r]
  rw [(show 1 + 0*(33 + 2*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(33 + 2*(r) + 1) = 35 + 2*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 35) (.mul (.lit 2) (.var 0))) rfl), (show 1 + 2*(33 + 2*(r) + 1) = 69 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 69) (.mul (.lit 4) (.var 0))) rfl), (show 1 + 3*(33 + 2*(r) + 1) = 103 + 6*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 103) (.mul (.lit 6) (.var 0))) rfl), (show 1 + 4*(33 + 2*(r) + 1) = 137 + 8*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 4) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 137) (.mul (.lit 8) (.var 0))) rfl), (show 1 + 5*(33 + 2*(r) + 1) = 171 + 10*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 5) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 171) (.mul (.lit 10) (.var 0))) rfl), (show 1 + 6*(33 + 2*(r) + 1) = 205 + 12*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 6) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 205) (.mul (.lit 12) (.var 0))) rfl), (show 1 + 7*(33 + 2*(r) + 1) = 239 + 14*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 7) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 239) (.mul (.lit 14) (.var 0))) rfl), (show 1 + 8*(33 + 2*(r) + 1) = 273 + 16*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 8) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1)))) (.add (.lit 273) (.mul (.lit 16) (.var 0))) rfl), (show (7 + 1 + 1)*1 + (153 + 9*(r)) = 162 + 9*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 7) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 153) (.mul (.lit 9) (.var 0)))) (.add (.lit 162) (.mul (.lit 9) (.var 0))) rfl)]

set_option maxRecDepth 200000 in
/-- **d = 9: balanced and irreducible.** -/
theorem d9_both (r : Nat) :
    bal (153 + 9 * r + (153 + 9 * r)) (co9.map (ev r)) = true ∧
    indec (304 + 18 * r + 2) (co9.map (ev r)) = true := by
  refine ⟨?_, indec_lin _ 306 18 r (show 306 + 18*(r) = 304 + 18*(r) + 2 from NatNorm.sound [r] (.add (.lit 306) (.mul (.lit 18) (.var 0))) (.add (.add (.lit 304) (.mul (.lit 18) (.var 0))) (.lit 2)) rfl) co9 co9_ok.1 co9_ok.2⟩
  rw [← d9_list r]
  exact ap_double_bal 7 (33 + 2 * r) (153 + 9 * r) 1 (288 + 18 * r)
    (show (7 + 1 + 1)*(33 + 2*(r) + 1) = 153 + 9*(r) + (153 + 9*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 7) (.lit 1)) (.lit 1)) (.add (.add (.lit 33) (.mul (.lit 2) (.var 0))) (.lit 1))) (.add (.add (.lit 153) (.mul (.lit 9) (.var 0))) (.add (.lit 153) (.mul (.lit 9) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (153 + 9*(r)) = (7 + 1 + 1)*1 + (1 + (143 + 9*(r))) from NatNorm.sound [r] (.add (.lit 153) (.mul (.lit 9) (.var 0))) (.add (.mul (.add (.add (.lit 7) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 143) (.mul (.lit 9) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (7 + 1 + 1)*1 + (7 + 1 + 1)*1 + (288 + 18*(r)) = 153 + 9*(r) + (153 + 9*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 7) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 7) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 288) (.mul (.lit 18) (.var 0)))) (.add (.add (.lit 153) (.mul (.lit 9) (.var 0))) (.add (.lit 153) (.mul (.lit 9) (.var 0)))) rfl)


def co10 : List (Nat × Nat) := [(1, 0), (21, 1), (41, 2), (61, 3), (81, 4), (101, 5), (121, 6), (141, 7), (161, 8), (181, 9), (110, 5), (180, 10)]

set_option maxRecDepth 200000 in
theorem co10_ok : co10.all (small 200 10) = true ∧ (splitsG co10).all (chkSplit 200 10) = true := ⟨rfl, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
theorem d10_list (r : Nat) : apL (8 + 1 + 1) 1 (19 + 1 * r + 1) ++ [(8 + 1 + 1) * 1 + (100 + 5 * r), 180 + 10 * r]
    = co10.map (ev r) := by
  show [1 + 0 * (19 + 1 * r + 1), 1 + 1 * (19 + 1 * r + 1), 1 + 2 * (19 + 1 * r + 1), 1 + 3 * (19 + 1 * r + 1), 1 + 4 * (19 + 1 * r + 1), 1 + 5 * (19 + 1 * r + 1), 1 + 6 * (19 + 1 * r + 1), 1 + 7 * (19 + 1 * r + 1), 1 + 8 * (19 + 1 * r + 1), 1 + 9 * (19 + 1 * r + 1), (8 + 1 + 1) * 1 + (100 + 5 * r), 180 + 10 * r] = [1 + 0 * r, 21 + 1 * r, 41 + 2 * r, 61 + 3 * r, 81 + 4 * r, 101 + 5 * r, 121 + 6 * r, 141 + 7 * r, 161 + 8 * r, 181 + 9 * r, 110 + 5 * r, 180 + 10 * r]
  rw [(show 1 + 0*(19 + 1*(r) + 1) = 1 + 0*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 0) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 1) (.mul (.lit 0) (.var 0))) rfl), (show 1 + 1*(19 + 1*(r) + 1) = 21 + 1*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 1) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 21) (.mul (.lit 1) (.var 0))) rfl), (show 1 + 2*(19 + 1*(r) + 1) = 41 + 2*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 2) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 41) (.mul (.lit 2) (.var 0))) rfl), (show 1 + 3*(19 + 1*(r) + 1) = 61 + 3*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 3) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 61) (.mul (.lit 3) (.var 0))) rfl), (show 1 + 4*(19 + 1*(r) + 1) = 81 + 4*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 4) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 81) (.mul (.lit 4) (.var 0))) rfl), (show 1 + 5*(19 + 1*(r) + 1) = 101 + 5*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 5) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 101) (.mul (.lit 5) (.var 0))) rfl), (show 1 + 6*(19 + 1*(r) + 1) = 121 + 6*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 6) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 121) (.mul (.lit 6) (.var 0))) rfl), (show 1 + 7*(19 + 1*(r) + 1) = 141 + 7*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 7) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 141) (.mul (.lit 7) (.var 0))) rfl), (show 1 + 8*(19 + 1*(r) + 1) = 161 + 8*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 8) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 161) (.mul (.lit 8) (.var 0))) rfl), (show 1 + 9*(19 + 1*(r) + 1) = 181 + 9*(r) from NatNorm.sound [r] (.add (.lit 1) (.mul (.lit 9) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1)))) (.add (.lit 181) (.mul (.lit 9) (.var 0))) rfl), (show (8 + 1 + 1)*1 + (100 + 5*(r)) = 110 + 5*(r) from NatNorm.sound [r] (.add (.mul (.add (.add (.lit 8) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 100) (.mul (.lit 5) (.var 0)))) (.add (.lit 110) (.mul (.lit 5) (.var 0))) rfl)]

set_option maxRecDepth 200000 in
/-- **d = 10: balanced and irreducible.** -/
theorem d10_both (r : Nat) :
    bal (100 + 5 * r + (100 + 5 * r)) (co10.map (ev r)) = true ∧
    indec (198 + 10 * r + 2) (co10.map (ev r)) = true := by
  refine ⟨?_, indec_lin _ 200 10 r (show 200 + 10*(r) = 198 + 10*(r) + 2 from NatNorm.sound [r] (.add (.lit 200) (.mul (.lit 10) (.var 0))) (.add (.add (.lit 198) (.mul (.lit 10) (.var 0))) (.lit 2)) rfl) co10 co10_ok.1 co10_ok.2⟩
  rw [← d10_list r]
  exact ap_double_bal 8 (19 + 1 * r) (100 + 5 * r) 1 (180 + 10 * r)
    (show (8 + 1 + 1)*(19 + 1*(r) + 1) = 100 + 5*(r) + (100 + 5*(r)) from NatNorm.sound [r] (.mul (.add (.add (.lit 8) (.lit 1)) (.lit 1)) (.add (.add (.lit 19) (.mul (.lit 1) (.var 0))) (.lit 1))) (.add (.add (.lit 100) (.mul (.lit 5) (.var 0))) (.add (.lit 100) (.mul (.lit 5) (.var 0)))) rfl)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [(show (100 + 5*(r)) = (8 + 1 + 1)*1 + (1 + (89 + 5*(r))) from NatNorm.sound [r] (.add (.lit 100) (.mul (.lit 5) (.var 0))) (.add (.mul (.add (.add (.lit 8) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.lit 1) (.add (.lit 89) (.mul (.lit 5) (.var 0))))) rfl)]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (show (8 + 1 + 1)*1 + (8 + 1 + 1)*1 + (180 + 10*(r)) = 100 + 5*(r) + (100 + 5*(r)) from NatNorm.sound [r] (.add (.add (.mul (.add (.add (.lit 8) (.lit 1)) (.lit 1)) (.lit 1)) (.mul (.add (.add (.lit 8) (.lit 1)) (.lit 1)) (.lit 1))) (.add (.lit 180) (.mul (.lit 10) (.var 0)))) (.add (.add (.lit 100) (.mul (.lit 5) (.var 0))) (.add (.lit 100) (.mul (.lit 5) (.var 0)))) rfl)

end APDoubleMore

#print axioms APDoubleMore.d7_both
#print axioms APDoubleMore.d9_both
#print axioms APDoubleMore.d10_both
