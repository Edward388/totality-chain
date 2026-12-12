/-
  hodge/OrbitDecomp2.lean — T41 cycle 186: Galois orbit decomposition of the full unreached sets, m = 64 … 78.

  Lean 4 core plus hodge/Orbits (orbit, dedup), hodge/Indecomp (indec), hodge/OrbitDecomp (union), rfl. For each m:
  the union of the twist orbits of the representatives has exactly u elements — the whole unreached set of length 6
  (a2_reachall, work/data/ckpt/agent2_T41/reach/all_<m>.jsonl) — and i of them have no balanced splitting.
    m = 64: 2 orbits (12), 12 irreducible;   66: 24 (378), 378;   70: 4 (60), 54;   72: 28 (384), 372;
    m = 78: 43 (804), 792.
  The reducible ones (m = 70, 72, 78) all contain m/2.
-/
import hodge.OrbitDecomp

namespace OrbitDecomp2
open Orbits Indecomp OrbitDecomp

def reps64 : List (List Nat) := [[1, 17, 33, 36, 49, 56], [2, 18, 34, 40, 48, 50]]

def reps66 : List (List Nat) := [[1, 5, 27, 38, 63, 64], [1, 5, 36, 38, 54, 64], [1, 5, 45, 46, 50, 51], [1, 6, 10, 54, 63, 64], [1, 8, 22, 50, 55, 62], [1, 8, 23, 52, 54, 60], [1, 9, 23, 51, 54, 60], [1, 9, 34, 46, 48, 60], [1, 10, 18, 51, 54, 64], [1, 10, 24, 46, 54, 63], [1, 10, 27, 36, 60, 64], [1, 10, 36, 42, 45, 64], [1, 10, 36, 45, 46, 60], [1, 12, 34, 45, 46, 60], [1, 18, 23, 37, 59, 60], [1, 20, 23, 36, 54, 64], [1, 22, 25, 31, 55, 64], [1, 23, 24, 34, 56, 60], [1, 23, 24, 36, 54, 60], [1, 24, 30, 34, 46, 63], [1, 24, 34, 39, 46, 54], [1, 25, 31, 37, 49, 55], [2, 8, 32, 44, 50, 62], [2, 9, 30, 46, 48, 63]]

def reps70 : List (List Nat) := [[1, 6, 43, 45, 57, 58], [1, 20, 24, 42, 61, 62], [1, 20, 29, 43, 57, 60], [1, 29, 35, 43, 45, 57]]

def reps72 : List (List Nat) := [[1, 6, 11, 59, 69, 70], [1, 10, 25, 57, 59, 64], [1, 10, 37, 50, 52, 66], [1, 10, 37, 50, 54, 64], [1, 10, 37, 54, 56, 58], [1, 11, 18, 57, 59, 70], [1, 11, 24, 51, 59, 70], [1, 11, 26, 50, 59, 69], [1, 13, 37, 49, 50, 66], [1, 19, 37, 40, 55, 64], [1, 19, 37, 48, 55, 56], [1, 26, 28, 37, 58, 66], [1, 26, 33, 37, 50, 69], [1, 26, 37, 40, 54, 58], [1, 26, 37, 42, 50, 60], [1, 26, 37, 48, 50, 54], [2, 8, 26, 54, 58, 68], [2, 10, 12, 58, 66, 68], [2, 10, 21, 50, 64, 69], [2, 10, 21, 57, 58, 68], [2, 10, 24, 54, 58, 68], [2, 10, 24, 56, 58, 66], [2, 10, 27, 50, 63, 64], [2, 10, 28, 52, 58, 66], [2, 10, 28, 54, 58, 64], [2, 10, 36, 50, 54, 64], [2, 14, 38, 50, 52, 60], [2, 28, 30, 38, 52, 66]]

def reps78 : List (List Nat) := [[1, 6, 12, 64, 75, 76], [1, 6, 42, 45, 64, 76], [1, 7, 31, 61, 64, 70], [1, 7, 44, 49, 59, 74], [1, 7, 44, 53, 59, 70], [1, 7, 53, 54, 59, 60], [1, 8, 27, 55, 69, 74], [1, 9, 20, 56, 73, 75], [1, 9, 42, 49, 61, 72], [1, 10, 41, 56, 62, 64], [1, 10, 45, 53, 62, 63], [1, 11, 40, 54, 56, 72], [1, 12, 21, 60, 64, 76], [1, 12, 28, 54, 64, 75], [1, 12, 32, 42, 73, 74], [1, 12, 42, 50, 53, 76], [1, 12, 42, 53, 54, 72], [1, 12, 43, 54, 55, 69], [1, 12, 43, 55, 60, 63], [1, 14, 40, 53, 54, 72], [1, 20, 21, 45, 73, 74], [1, 20, 31, 54, 56, 72], [1, 20, 43, 45, 62, 63], [1, 21, 44, 45, 53, 70], [1, 21, 45, 53, 54, 60], [1, 24, 27, 42, 64, 76], [1, 27, 28, 40, 66, 72], [1, 27, 28, 42, 64, 72], [1, 28, 30, 40, 63, 72], [1, 28, 32, 54, 59, 60], [1, 28, 36, 40, 54, 75], [1, 28, 40, 45, 54, 66], [1, 28, 42, 45, 54, 64], [1, 30, 42, 45, 53, 63], [1, 39, 42, 45, 53, 54], [2, 9, 28, 57, 63, 75], [2, 14, 32, 44, 68, 74], [2, 22, 28, 45, 63, 74], [2, 27, 28, 36, 66, 75], [2, 27, 28, 45, 66, 66], [2, 28, 30, 36, 63, 75], [2, 28, 30, 45, 63, 66], [2, 28, 32, 44, 58, 70]]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size64 : Nat.beq (union 64 reps64).length 12 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr64 : Nat.beq ((union 64 reps64).filter (indec 64)).length 12 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size66 : Nat.beq (union 66 reps66).length 378 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr66 : Nat.beq ((union 66 reps66).filter (indec 66)).length 378 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size70 : Nat.beq (union 70 reps70).length 60 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr70 : Nat.beq ((union 70 reps70).filter (indec 70)).length 54 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size72 : Nat.beq (union 72 reps72).length 384 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr72 : Nat.beq ((union 72 reps72).filter (indec 72)).length 372 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem size78 : Nat.beq (union 78 reps78).length 804 = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irr78 : Nat.beq ((union 78 reps78).filter (indec 78)).length 792 = true := rfl

end OrbitDecomp2

#print axioms OrbitDecomp2.size64
#print axioms OrbitDecomp2.irr64

#print axioms OrbitDecomp2.size66
#print axioms OrbitDecomp2.irr66

#print axioms OrbitDecomp2.size70
#print axioms OrbitDecomp2.irr70

#print axioms OrbitDecomp2.size72
#print axioms OrbitDecomp2.irr72

#print axioms OrbitDecomp2.size78
#print axioms OrbitDecomp2.irr78
