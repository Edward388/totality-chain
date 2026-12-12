/-
  hodge/HalfSplit.lean — T41 cycle 189: the reducible unreached characters at m = 36, 48, 54, 70, 72, 78 are m/2
  plus an indecomposable balanced 5-list.

  Lean 4 core plus hodge/Indecomp (bal, indec), rfl. The 68 rows below are all the unreached characters of length 6 at
  m = 36 (12), 48 (8), 54 (18), 70 (6), 72 (12), 78 (12) that have a balanced splitting (OrbitDecomp,
  OrbitDecomp2: 96 − 84, 100 − 92, 360 − 342, 60 − 54, 384 − 372, 804 − 792). For
  each: m/2 is an entry, the other five entries form a balanced list, and that 5-list has no balanced splitting —
  as at m = 62 (Reduce62). The singleton m/2 is balanced for every even m.
-/
import hodge.Indecomp

namespace HalfSplit
open Indecomp

def rest (m : Nat) (c : List Nat) : List Nat := c.filter (fun a => !(Nat.beq a (m / 2)))

def red : List (Nat × List Nat) :=
  [(36, [1, 5, 18, 25, 27, 32]),
   (36, [1, 5, 18, 27, 28, 29]),
   (36, [1, 13, 18, 20, 27, 29]),
   (36, [4, 9, 11, 18, 31, 35]),
   (36, [4, 13, 17, 18, 27, 29]),
   (36, [5, 16, 17, 18, 25, 27]),
   (36, [7, 8, 9, 18, 31, 35]),
   (36, [7, 9, 16, 18, 23, 35]),
   (36, [7, 9, 18, 19, 23, 32]),
   (36, [8, 13, 17, 18, 25, 27]),
   (36, [9, 11, 18, 19, 20, 31]),
   (36, [9, 11, 18, 19, 23, 28]),
   (48, [1, 17, 24, 27, 36, 39]),
   (48, [3, 5, 24, 36, 37, 39]),
   (48, [3, 15, 24, 25, 36, 41]),
   (48, [7, 12, 23, 24, 33, 45]),
   (48, [9, 11, 12, 24, 43, 45]),
   (48, [9, 12, 21, 24, 31, 47]),
   (48, [12, 19, 21, 24, 33, 35]),
   (48, [13, 15, 24, 27, 29, 36]),
   (54, [1, 7, 27, 38, 41, 48]),
   (54, [1, 22, 27, 29, 41, 42]),
   (54, [1, 27, 29, 30, 31, 44]),
   (54, [2, 5, 27, 37, 43, 48]),
   (54, [4, 5, 27, 37, 42, 47]),
   (54, [5, 24, 27, 28, 35, 43]),
   (54, [6, 11, 17, 27, 49, 52]),
   (54, [6, 13, 16, 27, 47, 53]),
   (54, [6, 27, 29, 31, 34, 35]),
   (54, [7, 12, 17, 27, 49, 50]),
   (54, [7, 17, 24, 27, 41, 46]),
   (54, [8, 13, 27, 30, 37, 47]),
   (54, [10, 23, 24, 25, 27, 53]),
   (54, [11, 19, 23, 27, 40, 42]),
   (54, [11, 19, 26, 27, 30, 49]),
   (54, [12, 13, 25, 27, 32, 53]),
   (54, [12, 14, 27, 31, 35, 43]),
   (54, [19, 20, 23, 25, 27, 48]),
   (70, [1, 29, 35, 43, 45, 57]),
   (70, [3, 17, 31, 35, 59, 65]),
   (70, [5, 11, 35, 39, 53, 67]),
   (70, [9, 23, 35, 37, 51, 55]),
   (70, [13, 25, 27, 35, 41, 69]),
   (70, [15, 19, 33, 35, 47, 61]),
   (72, [2, 10, 36, 50, 54, 64]),
   (72, [2, 10, 36, 54, 56, 58]),
   (72, [2, 26, 36, 40, 54, 58]),
   (72, [8, 18, 22, 36, 62, 70]),
   (72, [8, 26, 34, 36, 54, 58]),
   (72, [10, 32, 34, 36, 50, 54]),
   (72, [14, 16, 18, 36, 62, 70]),
   (72, [14, 18, 32, 36, 46, 70]),
   (72, [14, 18, 36, 38, 46, 64]),
   (72, [16, 26, 34, 36, 50, 54]),
   (72, [18, 22, 36, 38, 40, 62]),
   (72, [18, 22, 36, 38, 46, 56]),
   (78, [1, 39, 42, 45, 53, 54]),
   (78, [3, 7, 39, 59, 60, 66]),
   (78, [5, 31, 36, 39, 54, 69]),
   (78, [6, 29, 39, 48, 55, 57]),
   (78, [6, 30, 39, 41, 51, 67]),
   (78, [9, 24, 39, 42, 47, 73]),
   (78, [11, 27, 37, 39, 48, 72]),
   (78, [12, 17, 39, 43, 60, 63]),
   (78, [12, 18, 19, 39, 71, 75]),
   (78, [15, 18, 35, 39, 61, 66]),
   (78, [21, 23, 30, 39, 49, 72]),
   (78, [24, 25, 33, 36, 39, 77])]

set_option maxRecDepth 100000 in
theorem has_half : red.all (fun (m, c) => c.any (fun a => Nat.beq a (m / 2)) && Nat.beq (rest m c).length 5) = true := rfl

set_option maxRecDepth 100000 in
theorem half_bal : red.all (fun (m, _) => bal m [m / 2]) = true := rfl

set_option maxRecDepth 100000 in
theorem rest_bal : red.all (fun (m, c) => bal m (rest m c)) = true := rfl

set_option maxRecDepth 100000 in
theorem rest_indec : red.all (fun (m, c) => indec m (rest m c)) = true := rfl

set_option maxRecDepth 100000 in
theorem reducible : red.all (fun (m, c) => !(indec m c)) = true := rfl

end HalfSplit

#print axioms HalfSplit.has_half
#print axioms HalfSplit.half_bal
#print axioms HalfSplit.rest_bal
#print axioms HalfSplit.rest_indec
#print axioms HalfSplit.reducible
