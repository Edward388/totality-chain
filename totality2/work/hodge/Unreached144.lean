/-
  hodge/Unreached144.lean — T41 cycle 418 (goal G46, m = 144): the unreached characters of length 6 at m = 144
  (Kamiak a2_reach128, all_144.jsonl): 796 characters in 52 Galois orbits. The first pair family AP(a) + (2q + 4a,
  4q − 8a), q = 36, gives 22 of them (a = 1, 2, 3: orbits of 12, 6, 4), all irreducible. Two orbits (8 + 12
  characters) through m/2 = 72 are reducible, each = {72} ⊔ a balanced length-5 character, as at m = 140.
  The full decomposition (796 = 52 orbits, 50 irreducible): hodge/OrbitDecomp8 (Kamiak).
-/
import hodge.Unreached80

namespace Unreached144
open Orbits Indecomp OrbitDecomp Unreached80

/-- the first pair family [a, a+q, a+2q, a+3q, 2q+4a, 4q−8a], q = 36, a = 1, 2, 3 -/
def fam144 : List (List Nat) := [1, 2, 3].map (fun a => [a, a + 36, a + 72, a + 108, 72 + 4 * a, 144 - 8 * a])

set_option maxRecDepth 400000 in
theorem size144fam : Nat.beq (union 144 fam144).length 22 = true := rfl

set_option maxRecDepth 400000 in
theorem irr144fam : (union 144 fam144).all (indec 144) = true := rfl

set_option maxRecDepth 400000 in
theorem ap144fam : (union 144 fam144).all (hasAP 144) = true := rfl

def red144 : List (List Nat) := [[3, 51, 72, 81, 108, 117], [4, 20, 72, 100, 108, 128]]

set_option maxRecDepth 400000 in
theorem size144red : Nat.beq (union 144 red144).length 20 = true := rfl

set_option maxRecDepth 400000 in
theorem red144all : (union 144 red144).all (fun c => !(indec 144 c)) = true := rfl

theorem split144 : bal 144 [72] = true ∧ bal 144 [3, 51, 81, 108, 117] = true ∧ bal 144 [4, 20, 100, 108, 128] = true :=
  ⟨rfl, rfl, rfl⟩

end Unreached144

#print axioms Unreached144.size144fam
#print axioms Unreached144.irr144fam
#print axioms Unreached144.ap144fam
#print axioms Unreached144.size144red
#print axioms Unreached144.red144all
#print axioms Unreached144.split144
