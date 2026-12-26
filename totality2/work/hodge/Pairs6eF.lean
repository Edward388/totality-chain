/-
  hodge/Pairs6eF.lean — T41 goal G785 (Kamiak; the pieces x <= 6 split by the second entry, hodge/Pairs6fP1–6): for p = 37 every balanced length-6 character of the degree-37 Fermat
  fourfold is a union of three complementary pairs. 36 first-entry pieces hodge/Pairs6eP1 … Pairs6eP36, each rfl,
  assembled through Pairs6Bridge.badP_eq and Pairs6Split.badP_split.

  Lean 4 core plus hodge/Pairs6 (badP), hodge/Pairs6Bridge, hodge/Pairs6Split, hodge/Pairs6fP1–6, hodge/Pairs6eP7–36.
-/
import hodge.Pairs6
import hodge.Pairs6Bridge
import hodge.Pairs6fP1
import hodge.Pairs6fP2
import hodge.Pairs6fP3
import hodge.Pairs6fP4
import hodge.Pairs6fP5
import hodge.Pairs6fP6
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

namespace Pairs6eF
open Pairs6Split

theorem p37 : Pairs6.badP 37 = [] := by
  rw [Pairs6Bridge.badP_eq, badP_split, Pairs6fP1.ys]
  exact Pairs6fP1.flat_nil (badAt 37) _ ⟨Pairs6fP1.piece, Pairs6fP2.piece, Pairs6fP3.piece, Pairs6fP4.piece, Pairs6fP5.piece, Pairs6fP6.piece, Pairs6eP7.piece, Pairs6eP8.piece, Pairs6eP9.piece, Pairs6eP10.piece, Pairs6eP11.piece, Pairs6eP12.piece, Pairs6eP13.piece, Pairs6eP14.piece, Pairs6eP15.piece, Pairs6eP16.piece, Pairs6eP17.piece, Pairs6eP18.piece, Pairs6eP19.piece, Pairs6eP20.piece, Pairs6eP21.piece, Pairs6eP22.piece, Pairs6eP23.piece, Pairs6eP24.piece, Pairs6eP25.piece, Pairs6eP26.piece, Pairs6eP27.piece, Pairs6eP28.piece, Pairs6eP29.piece, Pairs6eP30.piece, Pairs6eP31.piece, Pairs6eP32.piece, Pairs6eP33.piece, Pairs6eP34.piece, Pairs6eP35.piece, Pairs6eP36.piece, trivial⟩

end Pairs6eF

#print axioms Pairs6eF.p37
