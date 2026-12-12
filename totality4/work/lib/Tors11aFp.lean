/-
  lib/Tors11aFp.lean — T46 shared library (G2238, for agent2 BSD (11a)): for p = 2, 3, 5 the reduction of the rational
  5-torsion of 11a is all of E(𝔽_p): the affine points of E over 𝔽_p (lib/Quat11Points.onE, Nat residues) are exactly
  the reductions of T, 2T, 3T, 4T (lib/Tors11a), so E(𝔽_p) ≅ ℤ/5 for p = 2, 3, 5.
    affL p          the affine points (x, y) ∈ [0, p)² of E mod p
    torsRed p       the reductions of the four affine torsion points, as Nat residues
    sameSet         every element of each list is in the other, and both have 4 elements
  Lean 4 core only, decided, no axioms.
-/
import lib.Quat11Points

namespace LibTors11aFp
open LibQuat11Points

def affL (p : Nat) : List (Nat × Nat) :=
  (rangeN p).foldr (fun x acc => ((rangeN p).filter (fun y => onE p x y)).map (fun y => (x, y)) ++ acc) []

def rd (p : Nat) (z : Int) : Nat := (z % (p : Int)).toNat

def torsRed (p : Nat) : List (Nat × Nat) :=
  [(rd p 5, rd p 5), (rd p 16, rd p (-61)), (rd p 16, rd p 60), (rd p 5, rd p (-6))]

def memB (P : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => false
  | Q :: l => decide (P = Q) || memB P l

def sameSet (l k : List (Nat × Nat)) : Bool :=
  l.all (fun P => memB P k) && k.all (fun P => memB P l) && decide (l.length = k.length)

/-- **E(𝔽_p) = reduction of E(ℚ)_tors** for p = 2, 3, 5 (four affine points plus O on each side). -/
theorem red_onto : sameSet (affL 2) (torsRed 2) = true ∧ sameSet (affL 3) (torsRed 3) = true ∧
    sameSet (affL 5) (torsRed 5) = true := by decide

/-- the affine point counts (4 = #E(𝔽_p) − 1) -/
theorem aff4 : (affL 2).length = 4 ∧ (affL 3).length = 4 ∧ (affL 5).length = 4 := by decide

end LibTors11aFp

#print axioms LibTors11aFp.red_onto
#print axioms LibTors11aFp.aff4
