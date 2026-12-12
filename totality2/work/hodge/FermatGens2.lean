/-
  hodge/FermatGens2.lean — T41 cycle 49: for m = 10 (n ≤ 8) and m = 15 (n ≤ 4) every Hodge character
  of the Fermat variety X_m^n is a sum of characters of length 2 and 4 (Hodge classes on Fermat curves'
  products of dimension ≤ 2: algebraic by Lefschetz (1,1) through Shioda's inductive structure) and
  curve×curve sextuples (two zero-sum triples). Checked by rfl with FermatGens.check.
-/
import hodge.FermatGens

namespace FermatGens2
open FermatGens

def G10 : List (List Nat) := [[1, 9], [2, 8], [3, 7], [4, 6], [5, 5], [1, 3, 8, 8], [1, 5, 6, 8], [1, 6, 6, 7], [2, 2, 7, 9], [2, 4, 5, 9], [2, 5, 6, 7], [3, 4, 4, 9], [3, 4, 5, 8], [1, 1, 6, 6, 8, 8], [2, 2, 4, 4, 9, 9], [2, 2, 6, 6, 7, 7], [3, 3, 4, 4, 8, 8]]
theorem gens10_hodge : G10.all (hodgeB 10 [1, 3, 7, 9]) = true := rfl
theorem split10_0 : zs 10 [1, 1, 8] && zs 10 [6, 6, 8] = true := rfl
theorem split10_1 : zs 10 [2, 4, 4] && zs 10 [2, 9, 9] = true := rfl
theorem split10_2 : zs 10 [2, 2, 6] && zs 10 [6, 7, 7] = true := rfl
theorem split10_3 : zs 10 [3, 3, 4] && zs 10 [4, 8, 8] = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover10_2 : check 10 [1, 3, 7, 9] G10 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover10_4 : check 10 [1, 3, 7, 9] G10 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover10_6 : check 10 [1, 3, 7, 9] G10 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover10_8 : check 10 [1, 3, 7, 9] G10 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover10_10 : check 10 [1, 3, 7, 9] G10 10 = true := rfl
def G15 : List (List Nat) := [[1, 14], [2, 13], [3, 12], [4, 11], [5, 10], [6, 9], [7, 8], [1, 6, 10, 13], [1, 6, 11, 12], [1, 7, 10, 12], [2, 5, 9, 14], [2, 5, 11, 12], [2, 7, 9, 12], [3, 4, 9, 14], [3, 4, 10, 13], [3, 5, 8, 14], [3, 6, 8, 13], [4, 7, 9, 10], [5, 6, 8, 11], [1, 2, 7, 11, 12, 12], [1, 4, 7, 10, 10, 13], [1, 6, 6, 8, 11, 13], [2, 4, 7, 9, 9, 14], [2, 5, 5, 8, 11, 14], [3, 3, 4, 8, 13, 14]]
theorem gens15_hodge : G15.all (hodgeB 15 [1, 2, 4, 7, 8, 11, 13, 14]) = true := rfl
theorem split15_0 : zs 15 [1, 2, 12] && zs 15 [7, 11, 12] = true := rfl
theorem split15_1 : zs 15 [1, 4, 10] && zs 15 [7, 10, 13] = true := rfl
theorem split15_2 : zs 15 [1, 6, 8] && zs 15 [6, 11, 13] = true := rfl
theorem split15_3 : zs 15 [2, 4, 9] && zs 15 [7, 9, 14] = true := rfl
theorem split15_4 : zs 15 [2, 5, 8] && zs 15 [5, 11, 14] = true := rfl
theorem split15_5 : zs 15 [3, 4, 8] && zs 15 [3, 13, 14] = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover15_2 : check 15 [1, 2, 4, 7, 8, 11, 13, 14] G15 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover15_4 : check 15 [1, 2, 4, 7, 8, 11, 13, 14] G15 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem cover15_6 : check 15 [1, 2, 4, 7, 8, 11, 13, 14] G15 6 = true := rfl

end FermatGens2

#print axioms FermatGens2.gens10_hodge
#print axioms FermatGens2.split10_0
#print axioms FermatGens2.split10_1
#print axioms FermatGens2.split10_2
#print axioms FermatGens2.split10_3
#print axioms FermatGens2.cover10_2
#print axioms FermatGens2.cover10_4
#print axioms FermatGens2.cover10_6
#print axioms FermatGens2.cover10_8
#print axioms FermatGens2.cover10_10
#print axioms FermatGens2.gens15_hodge
#print axioms FermatGens2.split15_0
#print axioms FermatGens2.split15_1
#print axioms FermatGens2.split15_2
#print axioms FermatGens2.split15_3
#print axioms FermatGens2.split15_4
#print axioms FermatGens2.split15_5
#print axioms FermatGens2.cover15_2
#print axioms FermatGens2.cover15_4
#print axioms FermatGens2.cover15_6
