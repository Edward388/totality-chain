/-
  hodge/Pairs6c.lean — T41 goal G697 (Kamiak): for p = 29 every balanced length-6 character of the degree-29 Fermat
  fourfold is a union of three complementary pairs. Split by the first entry (Pairs6Split.badP_split) into 28 pieces
  hodge/Pairs6cP1 … Pairs6cP28, each rfl.

  Lean 4 core plus hodge/Pairs6 (badP), hodge/Pairs6Split, hodge/Pairs6cP1–28.
-/
import hodge.Pairs6
import hodge.Pairs6Bridge
import hodge.Pairs6cP1
import hodge.Pairs6cP2
import hodge.Pairs6cP3
import hodge.Pairs6cP4
import hodge.Pairs6cP5
import hodge.Pairs6cP6
import hodge.Pairs6cP7
import hodge.Pairs6cP8
import hodge.Pairs6cP9
import hodge.Pairs6cP10
import hodge.Pairs6cP11
import hodge.Pairs6cP12
import hodge.Pairs6cP13
import hodge.Pairs6cP14
import hodge.Pairs6cP15
import hodge.Pairs6cP16
import hodge.Pairs6cP17
import hodge.Pairs6cP18
import hodge.Pairs6cP19
import hodge.Pairs6cP20
import hodge.Pairs6cP21
import hodge.Pairs6cP22
import hodge.Pairs6cP23
import hodge.Pairs6cP24
import hodge.Pairs6cP25
import hodge.Pairs6cP26
import hodge.Pairs6cP27
import hodge.Pairs6cP28

namespace Pairs6c
open Pairs6Split

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p29 : Pairs6.badP 29 = [] := by
  rw [Pairs6Bridge.badP_eq, badP_split]
  show badAt 29 1 ++ (badAt 29 2 ++ (badAt 29 3 ++ (badAt 29 4 ++ (badAt 29 5 ++ (badAt 29 6 ++ (badAt 29 7 ++ (badAt 29 8 ++ (badAt 29 9 ++ (badAt 29 10 ++ (badAt 29 11 ++ (badAt 29 12 ++ (badAt 29 13 ++ (badAt 29 14 ++ (badAt 29 15 ++ (badAt 29 16 ++ (badAt 29 17 ++ (badAt 29 18 ++ (badAt 29 19 ++ (badAt 29 20 ++ (badAt 29 21 ++ (badAt 29 22 ++ (badAt 29 23 ++ (badAt 29 24 ++ (badAt 29 25 ++ (badAt 29 26 ++ (badAt 29 27 ++ (badAt 29 28 ++ ([])))))))))))))))))))))))))))) = []
  rw [Pairs6cP1.piece, Pairs6cP2.piece, Pairs6cP3.piece, Pairs6cP4.piece, Pairs6cP5.piece, Pairs6cP6.piece, Pairs6cP7.piece, Pairs6cP8.piece, Pairs6cP9.piece, Pairs6cP10.piece, Pairs6cP11.piece, Pairs6cP12.piece, Pairs6cP13.piece, Pairs6cP14.piece, Pairs6cP15.piece, Pairs6cP16.piece, Pairs6cP17.piece, Pairs6cP18.piece, Pairs6cP19.piece, Pairs6cP20.piece, Pairs6cP21.piece, Pairs6cP22.piece, Pairs6cP23.piece, Pairs6cP24.piece, Pairs6cP25.piece, Pairs6cP26.piece, Pairs6cP27.piece, Pairs6cP28.piece]
  rfl

end Pairs6c

#print axioms Pairs6c.p29
