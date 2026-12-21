/-
  lib/acc/AccEwDiag.lean — T46 shared library, P vs NP cell 4 (A3-EW, easy witnesses), first piece: the diagonal
  step of the circuit lower-bound side. A decoder D reads an n-bit description w as a Boolean function D w; the
  diagonal hD x := !(D x x) differs from every D w on the input w itself, so no function with a description of n bits
  computes hD on length n. The second form takes functions indexed by numbers i < 2^n (inputs bitsW n i).
    diagD, diag_ne, diag_not_computed    Cantor form on descriptions
    diagN, diagN_ne, diagN_not_computed  index form: for every i < 2^n, diagN n g differs from g i at bitsW n i
  Read as the place where the NP case stops (survey A3EW_SURVEY 4.3): the inputs of length n are the only places
  the diagonal can differ, so it beats at most 2^n functions; a superpolynomial size s(n) needs descriptions longer
  than n, which this step cannot reach without padding the input.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCodeCost

namespace LibAccEwDiag
open LibAccFieldBits

theorem not_ne (b : Bool) : (!b) ≠ b := by
  cases b
  · exact fun h => Bool.noConfusion h
  · exact fun h => Bool.noConfusion h

/-- the diagonal of a decoder. -/
def diagD (D : List Bool → List Bool → Bool) (x : List Bool) : Bool := !(D x x)

theorem diag_ne (D : List Bool → List Bool → Bool) (w : List Bool) : diagD D w ≠ D w w := not_ne (D w w)

/-- **No n-bit description computes the diagonal on length n.** -/
theorem diag_not_computed (D : List Bool → List Bool → Bool) (n : Nat) (w : List Bool) (hw : w.length = n) :
    ¬ (∀ x : List Bool, x.length = n → D w x = diagD D x) :=
  fun h => diag_ne D w (h w hw).symm

/-- the diagonal over functions indexed by numbers. -/
def diagN (g : Nat → List Bool → Bool) (x : List Bool) : Bool := !(g (valW x) x)

theorem diagN_ne (n : Nat) (g : Nat → List Bool → Bool) (i : Nat) (hi : i < 2 ^ n) :
    diagN g (bitsW n i) ≠ g i (bitsW n i) := by
  show (!(g (valW (bitsW n i)) (bitsW n i))) ≠ g i (bitsW n i)
  rw [val_bits n i hi]
  exact not_ne _

/-- **Every function with index below 2^n misses the diagonal on length n.** -/
theorem diagN_not_computed (n : Nat) (g : Nat → List Bool → Bool) (i : Nat) (hi : i < 2 ^ n) :
    ¬ (∀ x : List Bool, x.length = n → g i x = diagN g x) :=
  fun h => diagN_ne n g i hi (h (bitsW n i) (len_bits n i)).symm

end LibAccEwDiag

#print axioms LibAccEwDiag.not_ne
#print axioms LibAccEwDiag.diag_ne
#print axioms LibAccEwDiag.diag_not_computed
#print axioms LibAccEwDiag.diagN_ne
#print axioms LibAccEwDiag.diagN_not_computed
