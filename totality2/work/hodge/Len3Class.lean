/-
  hodge/Len3Class.lean — T41 cycle 735 (goal G448): complete list of balanced length-3 characters (x ≤ y ≤ z,
  entries in (0, m)) for every 3 ≤ m ≤ 24, by rfl. Odd m: none (OddLength). Even m: the Triple family
  [a, h+a, 2h−2a], the m/2-entries {h} ⊔ pair, and sporadic ones only at m = 12, 14, 18, 20, 24.

  Lean 4 core plus hodge/Indecomp (bal), rfl.
-/
import hodge.Indecomp

namespace Len3Class
open Indecomp

def zs (m x y : Nat) : List (List Nat) := ((List.range m).filter (fun z => Nat.ble y z && Nat.ble 1 z)).map (fun z => [x, y, z])
def ys (m x : Nat) : List (List Nat) := (((List.range m).filter (fun y => Nat.ble x y)).map (fun y => zs m x y)).flatten
def triples (m : Nat) : List (List Nat) := (((List.range m).filter (fun x => Nat.ble 1 x)).map (fun x => ys m x)).flatten
def cls (m : Nat) : List (List Nat) := (triples m).filter (bal m)

set_option maxRecDepth 100000 in
theorem cls3 : cls 3 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls4 : cls 4 = [[1, 2, 3], [2, 2, 2]] := rfl
set_option maxRecDepth 100000 in
theorem cls5 : cls 5 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls6 : cls 6 = [[1, 3, 5], [1, 4, 4], [2, 2, 5], [2, 3, 4], [3, 3, 3]] := rfl
set_option maxRecDepth 100000 in
theorem cls7 : cls 7 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls8 : cls 8 = [[1, 4, 7], [1, 5, 6], [2, 3, 7], [2, 4, 6], [3, 4, 5], [4, 4, 4]] := rfl
set_option maxRecDepth 100000 in
theorem cls9 : cls 9 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls10 : cls 10 = [[1, 5, 9], [1, 6, 8], [2, 4, 9], [2, 5, 8], [2, 6, 7], [3, 4, 8], [3, 5, 7], [4, 5, 6], [5, 5, 5]] := rfl
set_option maxRecDepth 100000 in
theorem cls11 : cls 11 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls12 : cls 12 = [[1, 6, 11], [1, 7, 10], [1, 8, 9], [2, 5, 11], [2, 6, 10], [2, 8, 8], [3, 4, 11], [3, 6, 9], [3, 7, 8], [4, 4, 10], [4, 5, 9], [4, 6, 8], [5, 6, 7], [6, 6, 6]] := rfl
set_option maxRecDepth 100000 in
theorem cls13 : cls 13 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls14 : cls 14 = [[1, 7, 13], [1, 8, 12], [1, 9, 11], [2, 6, 13], [2, 7, 12], [2, 9, 10], [3, 5, 13], [3, 7, 11], [3, 8, 10], [4, 5, 12], [4, 6, 11], [4, 7, 10], [5, 7, 9], [6, 7, 8], [7, 7, 7]] := rfl
set_option maxRecDepth 100000 in
theorem cls15 : cls 15 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls16 : cls 16 = [[1, 8, 15], [1, 9, 14], [2, 7, 15], [2, 8, 14], [2, 10, 12], [3, 8, 13], [3, 10, 11], [4, 6, 14], [4, 8, 12], [5, 6, 13], [5, 8, 11], [6, 8, 10], [7, 8, 9], [8, 8, 8]] := rfl
set_option maxRecDepth 100000 in
theorem cls17 : cls 17 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls18 : cls 18 = [[1, 9, 17], [1, 10, 16], [1, 12, 14], [2, 8, 17], [2, 9, 16], [2, 11, 14], [2, 12, 13], [3, 9, 15], [3, 12, 12], [4, 6, 17], [4, 7, 16], [4, 9, 14], [4, 10, 13], [5, 6, 16], [5, 8, 14], [5, 9, 13], [6, 6, 15], [6, 9, 12], [6, 10, 11], [7, 8, 12], [7, 9, 11], [8, 9, 10], [9, 9, 9]] := rfl
set_option maxRecDepth 100000 in
theorem cls19 : cls 19 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls20 : cls 20 = [[1, 10, 19], [1, 11, 18], [1, 12, 17], [1, 13, 16], [2, 9, 19], [2, 10, 18], [2, 12, 16], [3, 8, 19], [3, 10, 17], [3, 11, 16], [3, 13, 14], [4, 7, 19], [4, 8, 18], [4, 9, 17], [4, 10, 16], [4, 12, 14], [5, 10, 15], [6, 7, 17], [6, 8, 16], [6, 10, 14], [7, 10, 13], [7, 11, 12], [8, 9, 13], [8, 10, 12], [9, 10, 11], [10, 10, 10]] := rfl
set_option maxRecDepth 100000 in
theorem cls21 : cls 21 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls22 : cls 22 = [[1, 11, 21], [1, 12, 20], [2, 10, 21], [2, 11, 20], [2, 13, 18], [3, 11, 19], [3, 14, 16], [4, 9, 20], [4, 11, 18], [4, 14, 15], [5, 11, 17], [5, 12, 16], [6, 8, 19], [6, 10, 17], [6, 11, 16], [7, 8, 18], [7, 11, 15], [8, 11, 14], [9, 11, 13], [10, 11, 12], [11, 11, 11]] := rfl
set_option maxRecDepth 100000 in
theorem cls23 : cls 23 = [] := rfl
set_option maxRecDepth 100000 in
theorem cls24 : cls 24 = [[1, 12, 23], [1, 13, 22], [1, 16, 19], [1, 17, 18], [2, 11, 23], [2, 12, 22], [2, 14, 20], [2, 16, 18], [3, 12, 21], [3, 15, 18], [4, 10, 22], [4, 12, 20], [4, 16, 16], [5, 8, 23], [5, 12, 19], [5, 13, 18], [5, 14, 17], [6, 7, 23], [6, 8, 22], [6, 9, 21], [6, 11, 19], [6, 12, 18], [6, 14, 16], [7, 10, 19], [7, 12, 17], [7, 13, 16], [8, 8, 20], [8, 10, 18], [8, 11, 17], [8, 12, 16], [9, 12, 15], [10, 12, 14], [11, 12, 13], [12, 12, 12]] := rfl

end Len3Class

#print axioms Len3Class.cls3
#print axioms Len3Class.cls4
#print axioms Len3Class.cls5
#print axioms Len3Class.cls6
#print axioms Len3Class.cls7
#print axioms Len3Class.cls8
#print axioms Len3Class.cls9
#print axioms Len3Class.cls10
#print axioms Len3Class.cls11
#print axioms Len3Class.cls12
#print axioms Len3Class.cls13
#print axioms Len3Class.cls14
#print axioms Len3Class.cls15
#print axioms Len3Class.cls16
#print axioms Len3Class.cls17
#print axioms Len3Class.cls18
#print axioms Len3Class.cls19
#print axioms Len3Class.cls20
#print axioms Len3Class.cls21
#print axioms Len3Class.cls22
#print axioms Len3Class.cls23
#print axioms Len3Class.cls24
