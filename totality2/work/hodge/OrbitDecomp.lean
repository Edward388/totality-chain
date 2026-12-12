/-
  hodge/OrbitDecomp.lean — T41 cycle 183: Galois orbit decomposition of the full unreached sets, m = 36 … 60.

  Lean 4 core plus hodge/Orbits (orbit, dedup), hodge/Indecomp (indec), rfl. For each row (m, reps, u, i):
  the union of the twist orbits of the representatives has exactly u elements — the whole unreached set of
  length 6 (all of them stored by a2_reachall, NUMERIC: work/data/ckpt/agent2_T41/reach/all_<m>.jsonl) — and
  i of them have no balanced splitting (checked here for every row except m = 54, whose count 342 is from
  Python; the m = 54 rfl is left for Kamiak).
    m = 36: 9 orbits (96), 84 irreducible;   39: 2 (12), 12;   48: 12 (100), 92;   50: 2 (40), 40;
    m = 54: 20 (360), 342;   56: 7 (72), 72;   60: 9 (98), 98.
  The reducible ones contain m/2 (m = 36, 48, 54) and split off a balanced 5-list, as at m = 62.
-/
import hodge.Orbits
import hodge.Indecomp

namespace OrbitDecomp
open Orbits Indecomp

def tbl : List (Nat × List (List Nat) × Nat × Nat) :=
  [(36, [[1, 4, 13, 27, 29, 34], [1, 5, 6, 29, 33, 34], [1, 5, 12, 27, 29, 34], [1, 5, 12, 28, 29, 33], [1, 5, 14, 26, 29, 33], [1, 5, 14, 27, 29, 32], [1, 5, 18, 25, 27, 32], [1, 7, 19, 25, 26, 30], [1, 14, 15, 19, 26, 33]], 96, 84),
   (39, [[1, 7, 16, 22, 34, 37], [1, 14, 16, 22, 29, 35]], 12, 12),
   (48, [[1, 6, 7, 39, 45, 46], [1, 7, 18, 34, 39, 45], [1, 13, 25, 28, 37, 40], [1, 14, 17, 27, 39, 46], [1, 16, 17, 27, 39, 44], [1, 16, 19, 25, 40, 43], [1, 17, 18, 25, 41, 42], [1, 17, 18, 27, 39, 42], [1, 17, 22, 27, 38, 39], [1, 17, 24, 27, 36, 39], [2, 9, 21, 33, 34, 45], [3, 15, 16, 27, 39, 44]], 100, 92),
   (50, [[1, 7, 27, 30, 41, 44], [1, 13, 22, 32, 40, 42]], 40, 40),
   (54, [[1, 4, 30, 31, 44, 52], [1, 5, 28, 37, 43, 48], [1, 5, 29, 41, 42, 44], [1, 6, 8, 44, 51, 52], [1, 6, 29, 31, 44, 51], [1, 7, 19, 36, 49, 50], [1, 7, 24, 38, 41, 51], [1, 7, 27, 38, 41, 48], [1, 7, 36, 38, 39, 41], [1, 8, 15, 42, 44, 52], [1, 8, 20, 38, 44, 51], [1, 8, 21, 36, 44, 52], [1, 8, 22, 30, 49, 52], [1, 8, 30, 34, 37, 52], [1, 8, 30, 37, 38, 48], [1, 8, 36, 37, 38, 42], [1, 10, 28, 37, 38, 48], [1, 20, 24, 28, 38, 51], [1, 20, 28, 33, 38, 42], [1, 20, 28, 36, 38, 39]], 360, 342),
   (56, [[1, 9, 29, 37, 42, 50], [1, 10, 29, 36, 42, 50], [1, 15, 29, 32, 43, 48], [1, 15, 29, 36, 43, 44], [1, 18, 21, 29, 49, 50], [1, 18, 29, 34, 42, 44], [2, 10, 21, 34, 49, 52]], 72, 72),
   (60, [[1, 3, 32, 44, 49, 51], [1, 7, 32, 41, 47, 52], [1, 8, 9, 49, 56, 57], [1, 13, 16, 41, 53, 56], [1, 16, 25, 31, 52, 55], [1, 17, 27, 31, 47, 57], [3, 4, 15, 51, 52, 55], [3, 4, 25, 45, 51, 52], [4, 16, 25, 28, 52, 55]], 98, 98)]

def union (m : Nat) (reps : List (List Nat)) : List (List Nat) := dedup (reps.flatMap (orbit m))

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem sizes : tbl.all (fun (m, reps, u, _) => Nat.beq (union m reps).length u) = true := rfl

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem irreducible : (tbl.filter (fun p => !(Nat.beq p.1 54))).all (fun (m, reps, _, i) => Nat.beq ((union m reps).filter (indec m)).length i) = true := rfl

end OrbitDecomp

#print axioms OrbitDecomp.sizes
#print axioms OrbitDecomp.irreducible
