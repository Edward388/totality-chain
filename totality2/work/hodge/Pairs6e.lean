/-
  hodge/Pairs6e.lean — T41 goal G785 (Kamiak): for p = 37 every balanced length-6 character of the degree-37 Fermat
  fourfold is a union of three complementary pairs. 36 first-entry pieces hodge/Pairs6eP1 … Pairs6eP36, each rfl,
  assembled through Pairs6Bridge.badP_eq and Pairs6Split.badP_split.

  Lean 4 core plus hodge/Pairs6 (badP), hodge/Pairs6Bridge, hodge/Pairs6Split, hodge/Pairs6eP1–36.
-/
import hodge.Pairs6
import hodge.Pairs6Bridge
import hodge.Pairs6eP1
import hodge.Pairs6eP2
import hodge.Pairs6eP3
import hodge.Pairs6eP4
import hodge.Pairs6eP5
import hodge.Pairs6eP6
import hodge.Pairs6eP7
import hodge.Pairs6eP8
import hodge.Pairs6eP9
import hodge.Pairs6eP10
import hodge.Pairs6eP11
import hodge.Pairs6eP12
import hodge.Pairs6eP13
import hodge.Pairs6eP14
import hodge.Pairs6eP15
import hodge.Pairs6eP16
import hodge.Pairs6eP17
import hodge.Pairs6eP18
import hodge.Pairs6eP19
import hodge.Pairs6eP20
import hodge.Pairs6eP21
import hodge.Pairs6eP22
import hodge.Pairs6eP23
import hodge.Pairs6eP24
import hodge.Pairs6eP25
import hodge.Pairs6eP26
import hodge.Pairs6eP27
import hodge.Pairs6eP28
import hodge.Pairs6eP29
import hodge.Pairs6eP30
import hodge.Pairs6eP31
import hodge.Pairs6eP32
import hodge.Pairs6eP33
import hodge.Pairs6eP34
import hodge.Pairs6eP35
import hodge.Pairs6eP36

namespace Pairs6e
open Pairs6Split

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem p37 : Pairs6.badP 37 = [] := by
  rw [Pairs6Bridge.badP_eq, badP_split]
  show badAt 37 1 ++ (badAt 37 2 ++ (badAt 37 3 ++ (badAt 37 4 ++ (badAt 37 5 ++ (badAt 37 6 ++ (badAt 37 7 ++ (badAt 37 8 ++ (badAt 37 9 ++ (badAt 37 10 ++ (badAt 37 11 ++ (badAt 37 12 ++ (badAt 37 13 ++ (badAt 37 14 ++ (badAt 37 15 ++ (badAt 37 16 ++ (badAt 37 17 ++ (badAt 37 18 ++ (badAt 37 19 ++ (badAt 37 20 ++ (badAt 37 21 ++ (badAt 37 22 ++ (badAt 37 23 ++ (badAt 37 24 ++ (badAt 37 25 ++ (badAt 37 26 ++ (badAt 37 27 ++ (badAt 37 28 ++ (badAt 37 29 ++ (badAt 37 30 ++ (badAt 37 31 ++ (badAt 37 32 ++ (badAt 37 33 ++ (badAt 37 34 ++ (badAt 37 35 ++ (badAt 37 36 ++ ([])))))))))))))))))))))))))))))))))))) = []
  rw [Pairs6eP1.piece, Pairs6eP2.piece, Pairs6eP3.piece, Pairs6eP4.piece, Pairs6eP5.piece, Pairs6eP6.piece, Pairs6eP7.piece, Pairs6eP8.piece, Pairs6eP9.piece, Pairs6eP10.piece, Pairs6eP11.piece, Pairs6eP12.piece, Pairs6eP13.piece, Pairs6eP14.piece, Pairs6eP15.piece, Pairs6eP16.piece, Pairs6eP17.piece, Pairs6eP18.piece, Pairs6eP19.piece, Pairs6eP20.piece, Pairs6eP21.piece, Pairs6eP22.piece, Pairs6eP23.piece, Pairs6eP24.piece, Pairs6eP25.piece, Pairs6eP26.piece, Pairs6eP27.piece, Pairs6eP28.piece, Pairs6eP29.piece, Pairs6eP30.piece, Pairs6eP31.piece, Pairs6eP32.piece, Pairs6eP33.piece, Pairs6eP34.piece, Pairs6eP35.piece, Pairs6eP36.piece]
  rfl

end Pairs6e

#print axioms Pairs6e.p37
