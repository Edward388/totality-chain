/-
  hodge/Pairs6b.lean — T41 goal G560 (Kamiak): for p = 23 every balanced length-6 character of the degree-23 Fermat
  fourfold is a union of three complementary pairs (p ≤ 19 in Pairs6Small / Pairs6). The single rfl exceeded the
  recursion limit, so the check is split by the first entry (Pairs6Split.badP_split) into 22 pieces
  hodge/Pairs6bP1 … Pairs6bP22, each rfl.

  Lean 4 core plus hodge/Pairs6 (badP), hodge/Pairs6Split, hodge/Pairs6bP1–22.
-/
import hodge.Pairs6
import hodge.Pairs6Bridge
import hodge.Pairs6bP1
import hodge.Pairs6bP2
import hodge.Pairs6bP3
import hodge.Pairs6bP4
import hodge.Pairs6bP5
import hodge.Pairs6bP6
import hodge.Pairs6bP7
import hodge.Pairs6bP8
import hodge.Pairs6bP9
import hodge.Pairs6bP10
import hodge.Pairs6bP11
import hodge.Pairs6bP12
import hodge.Pairs6bP13
import hodge.Pairs6bP14
import hodge.Pairs6bP15
import hodge.Pairs6bP16
import hodge.Pairs6bP17
import hodge.Pairs6bP18
import hodge.Pairs6bP19
import hodge.Pairs6bP20
import hodge.Pairs6bP21
import hodge.Pairs6bP22

namespace Pairs6b
open Pairs6Split

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p23 : Pairs6.badP 23 = [] := by
  rw [Pairs6Bridge.badP_eq, badP_split]
  show badAt 23 1 ++ (badAt 23 2 ++ (badAt 23 3 ++ (badAt 23 4 ++ (badAt 23 5 ++ (badAt 23 6 ++ (badAt 23 7 ++ (badAt 23 8 ++ (badAt 23 9 ++ (badAt 23 10 ++ (badAt 23 11 ++ (badAt 23 12 ++ (badAt 23 13 ++ (badAt 23 14 ++ (badAt 23 15 ++ (badAt 23 16 ++ (badAt 23 17 ++ (badAt 23 18 ++ (badAt 23 19 ++ (badAt 23 20 ++ (badAt 23 21 ++ (badAt 23 22 ++ ([])))))))))))))))))))))) = []
  rw [Pairs6bP1.piece, Pairs6bP2.piece, Pairs6bP3.piece, Pairs6bP4.piece, Pairs6bP5.piece, Pairs6bP6.piece, Pairs6bP7.piece, Pairs6bP8.piece, Pairs6bP9.piece, Pairs6bP10.piece, Pairs6bP11.piece, Pairs6bP12.piece, Pairs6bP13.piece, Pairs6bP14.piece, Pairs6bP15.piece, Pairs6bP16.piece, Pairs6bP17.piece, Pairs6bP18.piece, Pairs6bP19.piece, Pairs6bP20.piece, Pairs6bP21.piece, Pairs6bP22.piece]
  rfl

end Pairs6b

#print axioms Pairs6b.p23
