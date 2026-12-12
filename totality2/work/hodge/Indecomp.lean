/-
  hodge/Indecomp.lean — T41 cycle 168: the certified open characters have no balanced splitting.

  Lean 4 core, rfl. A list A is balanced for m if 2T_t(A) = |A|·m for every unit t (Shioda's condition at any
  length). For each certified open character c (m = 32, 33, 36, 56, 68, 70, 76, 78) no splitting c = A ⊔ B into
  two nonempty sub-multisets has both parts balanced; for m = 62 the only one is 31 ⊔ (1, 33, 35, 39, 47)
  (Reduce62), and that 5-list has none. So no block-wise reduction (pairs, m/2, Hodge sub-characters of any
  length) reaches these characters: they are irreducible obstructions of the inductive method.
-/
import hodge.FermatPrime

namespace Indecomp

def tsum (m t : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (t * a) % m + tsum m t l

def bal (m : Nat) (A : List Nat) : Bool :=
  (FermatPrime.units m).all (fun t => Nat.beq (tsum m t A + tsum m t A) (A.length * m))

/-- all (A, B) splittings of a list, as pairs of sub-multisets -/
def splits : List Nat → List (List Nat × List Nat)
  | [] => [([], [])]
  | x :: l => (splits l).flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)])

def indec (m : Nat) (c : List Nat) : Bool :=
  (splits c).all (fun p => p.1.isEmpty || p.2.isEmpty || !(bal m p.1 && bal m p.2))

def openChars : List (Nat × List Nat) :=
  [(32, [1, 9, 17, 20, 24, 25]), (33, [1, 4, 16, 22, 25, 31]), (36, [1, 4, 13, 27, 29, 34]),
   (56, [1, 9, 29, 37, 42, 50]), (68, [1, 18, 35, 38, 52, 60]), (70, [1, 6, 43, 45, 57, 58]),
   (76, [1, 20, 39, 42, 58, 68]), (78, [1, 6, 12, 64, 75, 76]), (62, [1, 33, 35, 39, 47])]

set_option maxRecDepth 100000 in
theorem indec_ok : openChars.all (fun p => indec p.1 p.2) = true := rfl

-- the 5-list of m = 62 is itself balanced (Reduce62), so the split 31 ⊔ rest is the only one
set_option maxRecDepth 100000 in
theorem rest62_bal : bal 62 [1, 33, 35, 39, 47] = true := rfl

end Indecomp

#print axioms Indecomp.indec_ok
#print axioms Indecomp.rest62_bal
