/-
  hodge/Q4Range.lean — T41 cycle 897 (goal G587b, finite range): for the q = 4 orbit-family character
    c(k, a) = [a + 3k, a + 2k, a + k, a] ⊔ [4k − 4a]   at m = 4k,
  for every 2 ≤ k ≤ 40 and 0 < a < k:  indec (4k) c(k, a) = true  ⇔  2a ≠ k ∧ 3a ≠ k ∧ 3a ≠ 2k  (rfl).
  The decompositions in the excluded cases are SplitFalse.q4_half, q4_third, q4_twothird for every k.

  Lean 4 core plus hodge/Indecomp (indec), rfl.
-/
import hodge.Indecomp

namespace Q4Range
open Indecomp

def c4 (k a : Nat) : List Nat := [a + 3 * k, a + 2 * k, a + k, a, 4 * k - 4 * a]

def crit (k a : Nat) : Bool := !(Nat.beq (2 * a) k || Nat.beq (3 * a) k || Nat.beq (3 * a) (2 * k))

def okK (k : Nat) : Bool := (List.range' 1 (k - 1)).all (fun a => Bool.beq (indec (4 * k) (c4 k a)) (crit k a))

set_option maxRecDepth 200000 in
theorem range40 : (List.range' 2 39).all okK = true := rfl

end Q4Range

#print axioms Q4Range.range40
