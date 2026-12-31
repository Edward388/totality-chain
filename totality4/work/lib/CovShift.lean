/-
  lib/CovShift.lean — T46 shared library: the pair covariance sum under translation and scaling (any commutative ring).

    covRow_shift / covPair_shift   translating x by c and y by d does not change covPair
    covRow_scale / covPair_scale   scaling x by c and y by d multiplies covPair by c d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId

namespace LibCovShift
open DetChain LibRing LibCovId

variable {R : Type} (K : CRing R)

def shiftP (c d : R) (p : R × R) : R × R := (K.add p.1 c, K.add p.2 d)
def scaleP (c d : R) (p : R × R) : R × R := (K.mul c p.1, K.mul d p.2)

theorem covRow_shift (c d : R) (a : R × R) : ∀ l : List (R × R),
    covRow K (shiftP K c d a) (l.map (shiftP K c d)) = covRow K a l
  | [] => rfl
  | b :: l => by
    show K.add (K.mul (sub K (K.add a.1 c) (K.add b.1 c)) (sub K (K.add a.2 d) (K.add b.2 d)))
        (covRow K (shiftP K c d a) (l.map (shiftP K c d))) =
      K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l)
    rw [covRow_shift c d a l]; unfold sub; lib_ring

theorem covPair_shift (c d : R) : ∀ l : List (R × R), covPair K (l.map (shiftP K c d)) = covPair K l
  | [] => rfl
  | a :: l => by
    show K.add (covRow K (shiftP K c d a) (l.map (shiftP K c d))) (covPair K (l.map (shiftP K c d))) =
      K.add (covRow K a l) (covPair K l)
    rw [covRow_shift K c d a l, covPair_shift c d l]

theorem covRow_scale (c d : R) (a : R × R) : ∀ l : List (R × R),
    covRow K (scaleP K c d a) (l.map (scaleP K c d)) = K.mul (K.mul c d) (covRow K a l)
  | [] => by show K.zero = K.mul (K.mul c d) K.zero; lib_ring
  | b :: l => by
    show K.add (K.mul (sub K (K.mul c a.1) (K.mul c b.1)) (sub K (K.mul d a.2) (K.mul d b.2)))
        (covRow K (scaleP K c d a) (l.map (scaleP K c d))) =
      K.mul (K.mul c d) (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l))
    rw [covRow_scale c d a l]; unfold sub; lib_ring

theorem covPair_scale (c d : R) : ∀ l : List (R × R),
    covPair K (l.map (scaleP K c d)) = K.mul (K.mul c d) (covPair K l)
  | [] => by show K.zero = K.mul (K.mul c d) K.zero; lib_ring
  | a :: l => by
    show K.add (covRow K (scaleP K c d a) (l.map (scaleP K c d))) (covPair K (l.map (scaleP K c d))) =
      K.mul (K.mul c d) (K.add (covRow K a l) (covPair K l))
    rw [covRow_scale K c d a l, covPair_scale c d l]; lib_ring

end LibCovShift

#print axioms LibCovShift.covPair_shift
#print axioms LibCovShift.covPair_scale

#print axioms LibCovShift.covRow_shift
#print axioms LibCovShift.covRow_scale
