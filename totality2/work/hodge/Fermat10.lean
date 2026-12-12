/-
  hodge/Fermat10.lean — T41 cycle 31: generators of the Hodge characters of X_10^n.

  Lean 4 core plus HodgeChain (hodgeB, units). Finite checks by rfl.

  Measured (Python, HODGE_LOG cycle 31): every Hodge multiset of exponents for m = 10 of length ≤ 12
  contains one of 17 indecomposable Hodge multisets — the 5 pairs, the 4 standard characters
  (a, a+5, −2a, 5) and 8 further ones, one Galois orbit of length 4 ([1,3,8,8], [3,4,4,9], [1,6,6,7],
  [2,2,7,9]) and one of length 6 ([1,1,6,6,8,8], …). Proved here:
    gens_hodge         all 17 satisfy Shioda's condition (X_10^n with n + 2 = their length)
    others_indecomp    the 8 further ones have no proper Hodge sub-multiset, and contain no pair:
                       they are not sums of linear-subspace and standard characters — new cycles
                       (Aoki's) are needed for them; for n = 2 they are algebraic by Lefschetz (1,1)
-/
import HodgeChain

namespace Fermat10
open HodgeChain

def hB (a : List Nat) : Bool := hodgeB 10 (a.length / 2 - 1) a

def gens : List (List Nat) :=
  [[1, 9], [2, 8], [3, 7], [4, 6], [5, 5],
   [1, 5, 6, 8], [2, 4, 5, 9], [2, 5, 6, 7], [3, 4, 5, 8],
   [1, 3, 8, 8], [3, 4, 4, 9], [1, 6, 6, 7], [2, 2, 7, 9],
   [1, 1, 6, 6, 8, 8], [2, 2, 4, 4, 9, 9], [2, 2, 6, 6, 7, 7], [3, 3, 4, 4, 8, 8]]

theorem gens_hodge : gens.all hB = true := rfl

/-- All sub-multisets (as sublists) of a list. -/
def subs : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => (subs l).map (fun s => x :: s) ++ subs l

/-- No proper sub-multiset of even length ≥ 2 is a Hodge character. -/
def indecomp (a : List Nat) : Bool :=
  (subs a).all (fun s => !(Nat.blt 1 s.length && Nat.blt s.length a.length && Nat.beq (s.length % 2) 0 && hB s))

def others : List (List Nat) :=
  [[1, 3, 8, 8], [3, 4, 4, 9], [1, 6, 6, 7], [2, 2, 7, 9],
   [1, 1, 6, 6, 8, 8], [2, 2, 4, 4, 9, 9], [2, 2, 6, 6, 7, 7], [3, 3, 4, 4, 8, 8]]

set_option maxRecDepth 100000 in
theorem others_indecomp : others.all indecomp = true := rfl

end Fermat10

#print axioms Fermat10.gens_hodge
#print axioms Fermat10.others_indecomp
