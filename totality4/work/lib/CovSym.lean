/-
  lib/CovSym.lean — T46 shared library: symmetry and diagonal of the pair covariance sum (any commutative ring).

    covPair_swap   swapping x and y does not change covPair
    covPair_diag   covPair of the pairs (x_i, x_i) is pairSq x
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId
import lib.PsumVar

namespace LibCovSym
open DetChain LibRing LibCovId LibPsumVar

variable {R : Type} (K : CRing R)

def swapP (p : R × R) : R × R := (p.2, p.1)

theorem covRow_swap (a : R × R) : ∀ l : List (R × R), covRow K (swapP a) (l.map swapP) = covRow K a l
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K a.2 b.2) (sub K a.1 b.1)) (covRow K (swapP a) (l.map swapP)) =
      K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l)
    rw [covRow_swap a l]; lib_ring

theorem covPair_swap : ∀ l : List (R × R), covPair K (l.map swapP) = covPair K l
  | [] => rfl
  | a :: l => by
    show K.add (covRow K (swapP a) (l.map swapP)) (covPair K (l.map swapP)) = K.add (covRow K a l) (covPair K l)
    rw [covRow_swap K a l, covPair_swap l]

theorem covRow_diag (a : R) : ∀ l : List R, covRow K (a, a) (l.map (fun x => (x, x))) = rowSq K a l
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K a b) (sub K a b)) (covRow K (a, a) (l.map (fun x => (x, x)))) =
      K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l)
    rw [covRow_diag a l]

theorem covPair_diag : ∀ l : List R, covPair K (l.map (fun x => (x, x))) = pairSq K l
  | [] => rfl
  | a :: l => by
    show K.add (covRow K (a, a) (l.map (fun x => (x, x)))) (covPair K (l.map (fun x => (x, x)))) =
      K.add (rowSq K a l) (pairSq K l)
    rw [covRow_diag K a l, covPair_diag l]

end LibCovSym

#print axioms LibCovSym.covPair_swap
#print axioms LibCovSym.covPair_diag

#print axioms LibCovSym.covRow_swap
#print axioms LibCovSym.covRow_diag
