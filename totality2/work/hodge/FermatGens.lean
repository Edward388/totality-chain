/-
  hodge/FermatGens.lean — T41 cycle 46: the Hodge semigroup of the Fermat varieties X_m^n for m = 6, 8
  is generated, up to length 10, by three kinds of characters (checked by rfl):
    pairs (a, m − a)                — algebraic: linear subspaces (Shioda)
    standard quadruples             — algebraic: Aoki–Shioda standard cycles
    two zero-sum triples (curve × curve) — algebraic: Lefschetz (1,1) on a product of Fermat curves
  m = 6: [1,1,4,4,4,4] = [1,1,4] + [4,4,4], [2,2,2,2,5,5] = [2,2,2] + [2,5,5];
  m = 8: [1,1,5,5,6,6] = [1,1,6] + [5,5,6], [2,2,3,3,7,7] = [2,3,3] + [2,7,7].
  So for m ∈ {6, 8} and dimension n ≤ 8 (length ≤ 10) every Hodge character is a sum of algebraic
  ones (the Hodge conjecture for these Fermat varieties, character by character, modulo the cited
  algebraicity of the three generator kinds). Measured to length 12 in numeric form (HODGE_LOG c46).
-/
namespace FermatGens

/-- ⟨t·a⟩ summed, compared with (L/2)·m. -/
def tsum (m t : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (t * a) % m + tsum m t l

def hodgeB (m : Nat) (U : List Nat) (c : List Nat) : Bool :=
  U.all (fun t => Nat.beq (tsum m t c + tsum m t c) (c.length * m))

/-- Remove one occurrence. -/
def erase1 (x : Nat) : List Nat → Option (List Nat)
  | [] => none
  | y :: l => if Nat.beq x y then some l else (erase1 x l).map (y :: ·)

def sub (c : List Nat) : List Nat → Option (List Nat)
  | [] => some c
  | g :: gs => match erase1 g c with
    | none => none
    | some c' => sub c' gs

/-- Is c a sum of generators from G? (fuel = length bound; explicit recursion, no propext) -/
def tryG (rec : List Nat → Bool) (c : List Nat) : List (List Nat) → Bool
  | [] => false
  | g :: gs => (match sub c g with
      | none => false
      | some c' => rec c') || tryG rec c gs

def cover (G : List (List Nat)) : Nat → List Nat → Bool
  | 0, c => c.isEmpty
  | f + 1, c => c.isEmpty || tryG (cover G f) c G

/-- Nondecreasing lists of length L with entries in [lo, m). -/
def multis (m : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | L + 1, lo => (List.range (m - lo)).flatMap (fun i => (multis m L (lo + i)).map ((lo + i) :: ·))

def check (m : Nat) (U : List Nat) (G : List (List Nat)) (L : Nat) : Bool :=
  (multis m L 1).all (fun c => !(hodgeB m U c) || cover G L c)

def G6 : List (List Nat) := [[1,5],[2,4],[3,3],[1,3,4,4],[2,2,3,5],[1,1,4,4,4,4],[2,2,2,2,5,5]]
def G8 : List (List Nat) := [[1,7],[2,6],[3,5],[4,4],[1,4,5,6],[2,3,4,7],[1,1,5,5,6,6],[2,2,3,3,7,7]]

def zs (m : Nat) (l : List Nat) : Bool := Nat.beq (l.foldr (· + ·) 0 % m) 0

theorem split6a : zs 6 [1,1,4] && zs 6 [4,4,4] = true := rfl
theorem split6b : zs 6 [2,2,2] && zs 6 [2,5,5] = true := rfl
theorem split8a : zs 8 [1,1,6] && zs 8 [5,5,6] = true := rfl
theorem split8b : zs 8 [2,3,3] && zs 8 [2,7,7] = true := rfl
theorem gens6_hodge : G6.all (hodgeB 6 [1,5]) = true := rfl
theorem gens8_hodge : G8.all (hodgeB 8 [1,3,5,7]) = true := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover6_2 : check 6 [1,5] G6 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover6_4 : check 6 [1,5] G6 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover6_6 : check 6 [1,5] G6 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover6_8 : check 6 [1,5] G6 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover6_10 : check 6 [1,5] G6 10 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover8_2 : check 8 [1,3,5,7] G8 2 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover8_4 : check 8 [1,3,5,7] G8 4 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover8_6 : check 8 [1,3,5,7] G8 6 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover8_8 : check 8 [1,3,5,7] G8 8 = true := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover8_10 : check 8 [1,3,5,7] G8 10 = true := rfl

end FermatGens
#print axioms FermatGens.split6a
#print axioms FermatGens.split6b
#print axioms FermatGens.split8a
#print axioms FermatGens.split8b
#print axioms FermatGens.gens6_hodge
#print axioms FermatGens.gens8_hodge
#print axioms FermatGens.cover6_2
#print axioms FermatGens.cover6_4
#print axioms FermatGens.cover6_6
#print axioms FermatGens.cover6_8
#print axioms FermatGens.cover6_10
#print axioms FermatGens.cover8_2
#print axioms FermatGens.cover8_4
#print axioms FermatGens.cover8_6
#print axioms FermatGens.cover8_8
#print axioms FermatGens.cover8_10
