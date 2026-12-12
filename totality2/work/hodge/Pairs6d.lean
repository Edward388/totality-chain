/-
  hodge/Pairs6d.lean — T41 goal G716 (Kamiak): for p = 31 every balanced length-6 character of the degree-31 Fermat
  fourfold is a union of three complementary pairs. 30 first-entry pieces hodge/Pairs6dP1 … Pairs6dP30, each rfl,
  assembled through Pairs6Bridge.badP_eq and Pairs6Split.badP_split.

  Lean 4 core plus hodge/Pairs6 (badP), hodge/Pairs6Bridge, hodge/Pairs6Split, hodge/Pairs6dP1–30.
-/
import hodge.Pairs6
import hodge.Pairs6Bridge
import hodge.Pairs6dP1
import hodge.Pairs6dP2
import hodge.Pairs6dP3
import hodge.Pairs6dP4
import hodge.Pairs6dP5
import hodge.Pairs6dP6
import hodge.Pairs6dP7
import hodge.Pairs6dP8
import hodge.Pairs6dP9
import hodge.Pairs6dP10
import hodge.Pairs6dP11
import hodge.Pairs6dP12
import hodge.Pairs6dP13
import hodge.Pairs6dP14
import hodge.Pairs6dP15
import hodge.Pairs6dP16
import hodge.Pairs6dP17
import hodge.Pairs6dP18
import hodge.Pairs6dP19
import hodge.Pairs6dP20
import hodge.Pairs6dP21
import hodge.Pairs6dP22
import hodge.Pairs6dP23
import hodge.Pairs6dP24
import hodge.Pairs6dP25
import hodge.Pairs6dP26
import hodge.Pairs6dP27
import hodge.Pairs6dP28
import hodge.Pairs6dP29
import hodge.Pairs6dP30

namespace Pairs6d
open Pairs6Split

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p31 : Pairs6.badP 31 = [] := by
  rw [Pairs6Bridge.badP_eq, badP_split]
  show badAt 31 1 ++ (badAt 31 2 ++ (badAt 31 3 ++ (badAt 31 4 ++ (badAt 31 5 ++ (badAt 31 6 ++ (badAt 31 7 ++ (badAt 31 8 ++ (badAt 31 9 ++ (badAt 31 10 ++ (badAt 31 11 ++ (badAt 31 12 ++ (badAt 31 13 ++ (badAt 31 14 ++ (badAt 31 15 ++ (badAt 31 16 ++ (badAt 31 17 ++ (badAt 31 18 ++ (badAt 31 19 ++ (badAt 31 20 ++ (badAt 31 21 ++ (badAt 31 22 ++ (badAt 31 23 ++ (badAt 31 24 ++ (badAt 31 25 ++ (badAt 31 26 ++ (badAt 31 27 ++ (badAt 31 28 ++ (badAt 31 29 ++ (badAt 31 30 ++ ([])))))))))))))))))))))))))))))) = []
  rw [Pairs6dP1.piece, Pairs6dP2.piece, Pairs6dP3.piece, Pairs6dP4.piece, Pairs6dP5.piece, Pairs6dP6.piece, Pairs6dP7.piece, Pairs6dP8.piece, Pairs6dP9.piece, Pairs6dP10.piece, Pairs6dP11.piece, Pairs6dP12.piece, Pairs6dP13.piece, Pairs6dP14.piece, Pairs6dP15.piece, Pairs6dP16.piece, Pairs6dP17.piece, Pairs6dP18.piece, Pairs6dP19.piece, Pairs6dP20.piece, Pairs6dP21.piece, Pairs6dP22.piece, Pairs6dP23.piece, Pairs6dP24.piece, Pairs6dP25.piece, Pairs6dP26.piece, Pairs6dP27.piece, Pairs6dP28.piece, Pairs6dP29.piece, Pairs6dP30.piece]
  rfl

end Pairs6d

#print axioms Pairs6d.p31
