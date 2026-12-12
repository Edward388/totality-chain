/-
  hodge/Len6Decomp2.lean — T41 goal G460b (Kamiak): the indecomposable balanced length-6 characters for
  13 ≤ m ≤ 18, by rfl: none for m = 13, 14, 16, 17; six for m = 15, eighteen for m = 18.

  Lean 4 core plus hodge/Len6Decomp (bad), rfl.
-/
import hodge.Len6Decomp

namespace Len6Decomp2
open Len6Decomp

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem e13 : bad 13 = [] := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem e14 : bad 14 = [] := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem e15 : bad 15 = [[1, 2, 7, 11, 12, 12], [1, 4, 7, 10, 10, 13], [1, 6, 6, 8, 11, 13], [2, 4, 7, 9, 9, 14], [2, 5, 5, 8, 11, 14], [3, 3, 4, 8, 13, 14]] := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem e16 : bad 16 = [] := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem e17 : bad 17 = [] := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in
theorem e18 : bad 18 = [[1, 1, 7, 14, 15, 16], [1, 1, 10, 13, 14, 15], [1, 2, 8, 14, 14, 15], [1, 2, 10, 13, 13, 15], [1, 7, 7, 8, 15, 16], [2, 2, 8, 13, 14, 15], [2, 3, 4, 11, 17, 17], [2, 3, 10, 11, 11, 17], [2, 4, 7, 13, 13, 15], [2, 7, 8, 8, 14, 15], [3, 4, 4, 10, 16, 17], [3, 4, 5, 8, 17, 17], [3, 4, 5, 10, 16, 16], [3, 4, 10, 10, 11, 16], [3, 5, 5, 8, 16, 17], [3, 5, 5, 11, 14, 16], [3, 5, 10, 11, 11, 14], [4, 7, 7, 8, 13, 15]] := rfl

end Len6Decomp2

#print axioms Len6Decomp2.e13
#print axioms Len6Decomp2.e14
#print axioms Len6Decomp2.e15
#print axioms Len6Decomp2.e16
#print axioms Len6Decomp2.e17
#print axioms Len6Decomp2.e18
