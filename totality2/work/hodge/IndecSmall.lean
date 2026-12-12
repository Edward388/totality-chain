/-
  hodge/IndecSmall.lean — T41 cycle 741 (goal G454): the indecomposable balanced characters of length 3 (m ≤ 24) and
  length 4 (m ≤ 16): those with no splitting into two nonempty balanced parts, by rfl.

  Lean 4 core plus hodge/Len4Class (cls, cls4), hodge/Indecomp (indec), rfl.
  These are the characters the inductive (pair / m/2 / block) method cannot reach at these m.
-/
import hodge.Len4Class

namespace IndecSmall
open Indecomp Len3Class Len4Class

set_option maxRecDepth 100000 in
theorem i3_3 : (cls 3).filter (indec 3) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_4 : (cls 4).filter (indec 4) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_5 : (cls 5).filter (indec 5) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_6 : (cls 6).filter (indec 6) = [[1, 4, 4], [2, 2, 5]] := rfl
set_option maxRecDepth 100000 in
theorem i3_7 : (cls 7).filter (indec 7) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_8 : (cls 8).filter (indec 8) = [[1, 5, 6], [2, 3, 7]] := rfl
set_option maxRecDepth 100000 in
theorem i3_9 : (cls 9).filter (indec 9) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_10 : (cls 10).filter (indec 10) = [[1, 6, 8], [2, 4, 9], [2, 6, 7], [3, 4, 8]] := rfl
set_option maxRecDepth 100000 in
theorem i3_11 : (cls 11).filter (indec 11) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_12 : (cls 12).filter (indec 12) = [[1, 7, 10], [1, 8, 9], [2, 5, 11], [2, 8, 8], [3, 4, 11], [3, 7, 8], [4, 4, 10], [4, 5, 9]] := rfl
set_option maxRecDepth 100000 in
theorem i3_13 : (cls 13).filter (indec 13) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_14 : (cls 14).filter (indec 14) = [[1, 8, 12], [1, 9, 11], [2, 6, 13], [2, 9, 10], [3, 5, 13], [3, 8, 10], [4, 5, 12], [4, 6, 11]] := rfl
set_option maxRecDepth 100000 in
theorem i3_15 : (cls 15).filter (indec 15) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_16 : (cls 16).filter (indec 16) = [[1, 9, 14], [2, 7, 15], [2, 10, 12], [3, 10, 11], [4, 6, 14], [5, 6, 13]] := rfl
set_option maxRecDepth 100000 in
theorem i3_17 : (cls 17).filter (indec 17) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_18 : (cls 18).filter (indec 18) = [[1, 10, 16], [1, 12, 14], [2, 8, 17], [2, 11, 14], [2, 12, 13], [3, 12, 12], [4, 6, 17], [4, 7, 16], [4, 10, 13], [5, 6, 16], [5, 8, 14], [6, 6, 15], [6, 10, 11], [7, 8, 12]] := rfl
set_option maxRecDepth 100000 in
theorem i3_19 : (cls 19).filter (indec 19) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_20 : (cls 20).filter (indec 20) = [[1, 11, 18], [1, 12, 17], [1, 13, 16], [2, 9, 19], [2, 12, 16], [3, 8, 19], [3, 11, 16], [3, 13, 14], [4, 7, 19], [4, 8, 18], [4, 9, 17], [4, 12, 14], [6, 7, 17], [6, 8, 16], [7, 11, 12], [8, 9, 13]] := rfl
set_option maxRecDepth 100000 in
theorem i3_21 : (cls 21).filter (indec 21) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_22 : (cls 22).filter (indec 22) = [[1, 12, 20], [2, 10, 21], [2, 13, 18], [3, 14, 16], [4, 9, 20], [4, 14, 15], [5, 12, 16], [6, 8, 19], [6, 10, 17], [7, 8, 18]] := rfl
set_option maxRecDepth 100000 in
theorem i3_23 : (cls 23).filter (indec 23) = [] := rfl
set_option maxRecDepth 100000 in
theorem i3_24 : (cls 24).filter (indec 24) = [[1, 13, 22], [1, 16, 19], [1, 17, 18], [2, 11, 23], [2, 14, 20], [2, 16, 18], [3, 15, 18], [4, 10, 22], [4, 16, 16], [5, 8, 23], [5, 13, 18], [5, 14, 17], [6, 7, 23], [6, 8, 22], [6, 9, 21], [6, 11, 19], [6, 14, 16], [7, 10, 19], [7, 13, 16], [8, 8, 20], [8, 10, 18], [8, 11, 17]] := rfl
set_option maxRecDepth 100000 in
theorem i4_3 : (cls4 3).filter (indec 3) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_4 : (cls4 4).filter (indec 4) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_5 : (cls4 5).filter (indec 5) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_6 : (cls4 6).filter (indec 6) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_7 : (cls4 7).filter (indec 7) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_8 : (cls4 8).filter (indec 8) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_9 : (cls4 9).filter (indec 9) = [[1, 4, 6, 7], [2, 3, 5, 8]] := rfl
set_option maxRecDepth 100000 in
theorem i4_10 : (cls4 10).filter (indec 10) = [[1, 3, 8, 8], [1, 6, 6, 7], [2, 2, 7, 9], [3, 4, 4, 9]] := rfl
set_option maxRecDepth 100000 in
theorem i4_11 : (cls4 11).filter (indec 11) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_12 : (cls4 12).filter (indec 12) = [[1, 4, 9, 10], [1, 5, 9, 9], [1, 7, 8, 8], [2, 3, 8, 11], [2, 5, 8, 9], [3, 3, 7, 11], [3, 4, 7, 10], [4, 4, 5, 11]] := rfl
set_option maxRecDepth 100000 in
theorem i4_13 : (cls4 13).filter (indec 13) = [] := rfl
set_option maxRecDepth 100000 in
theorem i4_14 : (cls4 14).filter (indec 14) = [[1, 4, 11, 12], [1, 8, 9, 10], [2, 3, 10, 13], [2, 6, 9, 11], [3, 5, 8, 12], [4, 5, 6, 13]] := rfl
set_option maxRecDepth 100000 in
theorem i4_15 : (cls4 15).filter (indec 15) = [[1, 6, 10, 13], [1, 6, 11, 12], [1, 7, 10, 12], [2, 5, 9, 14], [2, 5, 11, 12], [2, 7, 9, 12], [3, 4, 9, 14], [3, 4, 10, 13], [3, 5, 8, 14], [3, 6, 8, 13], [4, 7, 9, 10], [5, 6, 8, 11]] := rfl
set_option maxRecDepth 100000 in
theorem i4_16 : (cls4 16).filter (indec 16) = [[1, 9, 10, 12], [2, 5, 12, 13], [3, 4, 11, 14], [4, 6, 7, 15]] := rfl

end IndecSmall

#print axioms IndecSmall.i3_3
#print axioms IndecSmall.i3_4
#print axioms IndecSmall.i3_5
#print axioms IndecSmall.i3_6
#print axioms IndecSmall.i3_7
#print axioms IndecSmall.i3_8
#print axioms IndecSmall.i3_9
#print axioms IndecSmall.i3_10
#print axioms IndecSmall.i3_11
#print axioms IndecSmall.i3_12
#print axioms IndecSmall.i3_13
#print axioms IndecSmall.i3_14
#print axioms IndecSmall.i3_15
#print axioms IndecSmall.i3_16
#print axioms IndecSmall.i3_17
#print axioms IndecSmall.i3_18
#print axioms IndecSmall.i3_19
#print axioms IndecSmall.i3_20
#print axioms IndecSmall.i3_21
#print axioms IndecSmall.i3_22
#print axioms IndecSmall.i3_23
#print axioms IndecSmall.i3_24
#print axioms IndecSmall.i4_3
#print axioms IndecSmall.i4_4
#print axioms IndecSmall.i4_5
#print axioms IndecSmall.i4_6
#print axioms IndecSmall.i4_7
#print axioms IndecSmall.i4_8
#print axioms IndecSmall.i4_9
#print axioms IndecSmall.i4_10
#print axioms IndecSmall.i4_11
#print axioms IndecSmall.i4_12
#print axioms IndecSmall.i4_13
#print axioms IndecSmall.i4_14
#print axioms IndecSmall.i4_15
#print axioms IndecSmall.i4_16
