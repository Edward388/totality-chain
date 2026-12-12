/-
  hodge/OrbitIndec.lean — T41 cycle 180: every member of the twelve one-orbit unreached sets is irreducible.

  Lean 4 core plus hodge/Orbits (orbit, table), hodge/Indecomp (indec), rfl. For m = 25, 32, 33, 35, 40, 42, 44,
  45, 52, 68, 76 every twist of the representative has no splitting into two nonempty balanced parts; for m = 62
  every twist splits only as 31 ⊔ (balanced 5-list) (the twist fixes 31 = m/2).
    orbit_indec    the eleven orbits: all members indecomposable
    orbit62_dec    m = 62: all six members decomposable, each contains 31
  With Orbits.orbit_sizes the whole measured unreached set of length 6 is irreducible for these eleven m.
-/
import hodge.Orbits
import hodge.Indecomp

namespace OrbitIndec
open Orbits Indecomp

def table11 : List (Nat × List Nat) :=
  [(25, [1, 6, 11, 16, 20, 21]), (32, [1, 9, 17, 20, 24, 25]), (33, [1, 4, 16, 22, 25, 31]),
   (35, [1, 8, 15, 22, 29, 30]), (40, [1, 9, 17, 25, 33, 35]), (42, [2, 10, 16, 27, 33, 38]),
   (44, [1, 12, 23, 26, 34, 36]), (45, [1, 19, 20, 28, 30, 37]), (52, [1, 14, 27, 30, 40, 44]),
   (68, [1, 18, 35, 38, 52, 60]), (76, [1, 20, 39, 42, 58, 68])]

set_option maxRecDepth 200000 in
theorem orbit_indec : table11.all (fun p => (orbit p.1 p.2).all (fun c => indec p.1 c)) = true := rfl

set_option maxRecDepth 200000 in
theorem orbit62_dec : (orbit 62 [1, 31, 33, 35, 39, 47]).all (fun c => !(indec 62 c) && c.any (fun x => Nat.beq x 31)) = true := rfl

end OrbitIndec

#print axioms OrbitIndec.orbit_indec
#print axioms OrbitIndec.orbit62_dec
