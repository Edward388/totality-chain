/-
  hodge/APDouble2.lean — T41 cycle 299 (goal G42): the d = 2 APDouble character [1, 1+h, 2+h, 2h−4] (length 4, m = 2h)
  is balanced and irreducible for every h ≥ 5 (h = 5 + r), by APDouble.ap_double_bal and the t = 1 reflection.
  (Length 4 = Fermat surfaces, where these classes are algebraic by Lefschetz (1,1).)
-/
import hodge.APDouble
import hodge.APPairIrrGen

namespace APDouble2
open Indecomp APPairIrrGen APDouble

def co2 : List (Nat × Nat) := [(1, 0), (6, 1), (7, 1), (6, 2)]

theorem co2_ok : co2.all (small 10 2) = true ∧ (splitsG co2).all (chkSplit 10 2) = true := ⟨rfl, rfl⟩

theorem d2_list (r : Nat) : apL (0 + 1 + 1) 1 (4 + r + 1) ++ [(0 + 1 + 1) * 1 + (5 + r), 6 + 2 * r] = co2.map (ev r) := by
  show [1 + 0 * (4 + r + 1), 1 + 1 * (4 + r + 1), (0 + 1 + 1) * 1 + (5 + r), 6 + 2 * r]
    = [1 + 0 * r, 6 + 1 * r, 7 + 1 * r, 6 + 2 * r]
  rw [show 1 + 0 * (4 + r + 1) = 1 + 0 * r by lib_nat, show 1 + 1 * (4 + r + 1) = 6 + 1 * r by lib_nat,
    show (0 + 1 + 1) * 1 + (5 + r) = 7 + 1 * r by lib_nat]

theorem d2_both (r : Nat) :
    bal (5 + r + (5 + r)) (co2.map (ev r)) = true ∧ indec (8 + 2 * r + 2) (co2.map (ev r)) = true := by
  refine ⟨?_, indec_lin _ 10 2 r (by lib_nat) co2 co2_ok.1 co2_ok.2⟩
  rw [← d2_list r]
  exact ap_double_bal 0 (4 + r) (5 + r) 1 (6 + 2 * r) (by lib_nat)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_left 1 _))
    (by rw [show 5 + r = (0 + 1 + 1) * 1 + (1 + (2 + r)) by lib_nat]
        exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 _)))
    (by lib_nat)

end APDouble2

#print axioms APDouble2.d2_both
