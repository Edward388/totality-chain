/-
  hodge/APDoubleIrr.lean — T41 cycle 287 (goal G30): irreducibility of the AP_d + duplication-pair characters of
  APDouble for d = 3, 6, 8 (a = 1), symbolically in the size, by the t = 1 reflection test of APPairIrrGen.

  Lean 4 core plus hodge/APPairIrrGen (indec_lin, ev, chkSplit, small, splitsG), rfl on the coefficient lists.
    d = 3: m = 30 + 6r,  [1, 11+2r, 21+4r, 18+3r, 24+6r]                (p = 5 + r, q = 2p)
    d = 6: m = 78 + 6r,  [1 + 13k + kr (k < 6), 45+3r, 66+6r]           (q = 13 + r)
    d = 8: m = 128 + 8r, [1 + 16k + kr (k < 8), 72+4r, 112+8r]          (q = 16 + r)
  (d = 4 is APPairIrrGen; for d = 5 the t = 1 test does not separate every splitting.)
-/
import hodge.APPairIrrGen

namespace APDoubleIrr
open Indecomp APPairIrrGen

def co3 : List (Nat × Nat) := [(1, 0), (11, 2), (21, 4), (18, 3), (24, 6)]
def co6 : List (Nat × Nat) := [(1, 0), (14, 1), (27, 2), (40, 3), (53, 4), (66, 5), (45, 3), (66, 6)]
def co8 : List (Nat × Nat) := [(1, 0), (17, 1), (33, 2), (49, 3), (65, 4), (81, 5), (97, 6), (113, 7), (72, 4), (112, 8)]

theorem co3_ok : co3.all (small 30 6) = true ∧ (splitsG co3).all (chkSplit 30 6) = true := ⟨rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem co6_ok : co6.all (small 78 6) = true ∧ (splitsG co6).all (chkSplit 78 6) = true := ⟨rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem co8_ok : co8.all (small 128 8) = true ∧ (splitsG co8).all (chkSplit 128 8) = true := ⟨rfl, rfl⟩

theorem d3_indec (r : Nat) : indec (28 + 6 * r + 2) (co3.map (ev r)) = true :=
  indec_lin _ 30 6 r (by rw [Nat.add_right_comm]) co3 co3_ok.1 co3_ok.2

theorem d6_indec (r : Nat) : indec (76 + 6 * r + 2) (co6.map (ev r)) = true :=
  indec_lin _ 78 6 r (by rw [Nat.add_right_comm]) co6 co6_ok.1 co6_ok.2

theorem d8_indec (r : Nat) : indec (126 + 8 * r + 2) (co8.map (ev r)) = true :=
  indec_lin _ 128 8 r (by rw [Nat.add_right_comm]) co8 co8_ok.1 co8_ok.2

end APDoubleIrr

#print axioms APDoubleIrr.co3_ok
#print axioms APDoubleIrr.co6_ok
#print axioms APDoubleIrr.co8_ok
#print axioms APDoubleIrr.d3_indec
#print axioms APDoubleIrr.d6_indec
#print axioms APDoubleIrr.d8_indec
