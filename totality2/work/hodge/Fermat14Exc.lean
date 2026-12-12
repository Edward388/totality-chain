/-
  hodge/Fermat14Exc.lean — T41 cycle 55: the m = 14 exceptional sextuples are indecomposable.

  Lean 4 core plus hodge/FermatGens (hodgeB, zs). For m = 14 (units 1, 3, 5, 9, 11, 13) the Hodge
  characters (1,1,9,9,11,11) and (3,3,5,5,13,13) of X_14^4
    · are Hodge                                     (exc_hodge)
    · have no Hodge sub-character of length 2 or 4  (no_sub: so no product decomposition)
    · have no split into two zero-sum triples       (no_cc)
  so the inductive structure (surfaces, products of curves) does not reach them: the first open
  cases of the method for m = 14, n = 4 (they are the Galois orbit of one character up to t·).
-/
import hodge.FermatGens

namespace Fermat14Exc
open FermatGens

def U14 : List Nat := [1, 3, 5, 9, 11, 13]
def E1 : List Nat := [1, 1, 9, 9, 11, 11]
def E2 : List Nat := [3, 3, 5, 5, 13, 13]

/-- all sublists (as index choices) of a list -/
def subs : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => (subs l).map (x :: ·) ++ subs l

def compl (c s : List Nat) : List Nat := (sub c s).getD []

def noSub (c : List Nat) : Bool :=
  (subs c).all (fun s => !((Nat.beq s.length 2 || Nat.beq s.length 4) && hodgeB 14 U14 s))

def noCC (c : List Nat) : Bool :=
  (subs c).all (fun s => !(Nat.beq s.length 3 && zs 14 s && zs 14 (compl c s)))

theorem exc_hodge : hodgeB 14 U14 E1 && hodgeB 14 U14 E2 = true := rfl
theorem no_sub : noSub E1 && noSub E2 = true := rfl
theorem no_cc : noCC E1 && noCC E2 = true := rfl
/-- E2 = 3·E1 (mod 14): one Galois orbit. -/
theorem galois : (E1.map (fun x => (3 * x) % 14)) = [3, 3, 13, 13, 5, 5] := rfl

end Fermat14Exc

#print axioms Fermat14Exc.exc_hodge
#print axioms Fermat14Exc.no_sub
#print axioms Fermat14Exc.no_cc
#print axioms Fermat14Exc.galois
