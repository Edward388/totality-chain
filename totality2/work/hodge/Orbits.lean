/-
  hodge/Orbits.lean — T41 cycle 177: for twelve m the whole unreached set is one Galois orbit.

  Lean 4 core plus hodge/FermatPrime (units), rfl. orbit m c = the distinct sorted twists (t·c mod m), t a unit.
    orbit_sizes   for m = 25, 32, 33, 35, 40, 42, 44, 45, 52, 62, 68, 76 the orbit of the first stored unreached
                  character has exactly as many elements as the measured unreached set of length 6
                  (4, 4, 4, 6, 4, 6, 10, 6, 12, 6, 16, 18; NUMERIC_HODGE_REACH.jsonl)
  Since twisting preserves the Hodge condition (GaloisOrbit.twist_hodge) and the method's closure (lines,
  standard characters, pairs and splittings are twist-stable), the unreached set is twist-stable; equal sizes
  then mean it is exactly one orbit: one certificate per m covers it. For the other m (36, 39, 48, 50, 54, 56, 60,
  64, 66, 70, 72, 78) the unreached set is a union of several orbits.
-/
import hodge.FermatPrime

namespace Orbits

def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if Nat.ble x y = true then x :: y :: l else y :: ins x l

def isort : List Nat → List Nat
  | [] => []
  | x :: l => ins x (isort l)

def leq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: a, y :: b => Nat.beq x y && leq a b

def dedup : List (List Nat) → List (List Nat)
  | [] => []
  | c :: l => if (dedup l).any (fun d => leq c d) = true then dedup l else c :: dedup l

def orbit (m : Nat) (c : List Nat) : List (List Nat) :=
  dedup ((FermatPrime.units m).map (fun t => isort (c.map (fun a => (t * a) % m))))

def table : List (Nat × List Nat × Nat) :=
  [(25, [1, 6, 11, 16, 20, 21], 4), (32, [1, 9, 17, 20, 24, 25], 4), (33, [1, 4, 16, 22, 25, 31], 4),
   (35, [1, 8, 15, 22, 29, 30], 6), (40, [1, 9, 17, 25, 33, 35], 4), (42, [2, 10, 16, 27, 33, 38], 6),
   (44, [1, 12, 23, 26, 34, 36], 10), (45, [1, 19, 20, 28, 30, 37], 6), (52, [1, 14, 27, 30, 40, 44], 12),
   (62, [1, 31, 33, 35, 39, 47], 6), (68, [1, 18, 35, 38, 52, 60], 16), (76, [1, 20, 39, 42, 58, 68], 18)]

set_option maxRecDepth 100000 in
theorem orbit_sizes : table.all (fun p => Nat.beq (orbit p.1 p.2.1).length p.2.2) = true := rfl

end Orbits

#print axioms Orbits.orbit_sizes
