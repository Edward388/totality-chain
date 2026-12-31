/-
  lib/CovBilin.lean — T46 shared library: bilinearity of the pair covariance sum (any commutative ring).

  For a list of triples t = (x, (y, z)):
    covPair_add   covPair (x, y + z) = covPair (x, y) + covPair (x, z)
    covPair_smul  covPair (x, c y)   = c · covPair (x, y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId

namespace LibCovBilin
open DetChain LibRing LibCovId

variable {R : Type} (K : CRing R)

def pYZ (t : R × (R × R)) : R × R := (t.1, K.add t.2.1 t.2.2)
def pY (t : R × (R × R)) : R × R := (t.1, t.2.1)
def pZ (t : R × (R × R)) : R × R := (t.1, t.2.2)

theorem covRow_add (a : R × (R × R)) : ∀ l : List (R × (R × R)),
    covRow K (pYZ K a) (l.map (pYZ K)) = K.add (covRow K (pY a) (l.map pY)) (covRow K (pZ a) (l.map pZ))
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | b :: l => by
    show K.add (K.mul (sub K a.1 b.1) (sub K (K.add a.2.1 a.2.2) (K.add b.2.1 b.2.2))) (covRow K (pYZ K a) (l.map (pYZ K))) =
      K.add (K.add (K.mul (sub K a.1 b.1) (sub K a.2.1 b.2.1)) (covRow K (pY a) (l.map pY)))
        (K.add (K.mul (sub K a.1 b.1) (sub K a.2.2 b.2.2)) (covRow K (pZ a) (l.map pZ)))
    rw [covRow_add a l]; unfold sub; lib_ring

theorem covPair_add : ∀ l : List (R × (R × R)),
    covPair K (l.map (pYZ K)) = K.add (covPair K (l.map pY)) (covPair K (l.map pZ))
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | a :: l => by
    show K.add (covRow K (pYZ K a) (l.map (pYZ K))) (covPair K (l.map (pYZ K))) =
      K.add (K.add (covRow K (pY a) (l.map pY)) (covPair K (l.map pY)))
        (K.add (covRow K (pZ a) (l.map pZ)) (covPair K (l.map pZ)))
    rw [covRow_add K a l, covPair_add l]; lib_ring

def smulY (c : R) (p : R × R) : R × R := (p.1, K.mul c p.2)

theorem covRow_smul (c : R) (a : R × R) : ∀ l : List (R × R),
    covRow K (smulY K c a) (l.map (smulY K c)) = K.mul c (covRow K a l)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | b :: l => by
    show K.add (K.mul (sub K a.1 b.1) (sub K (K.mul c a.2) (K.mul c b.2))) (covRow K (smulY K c a) (l.map (smulY K c))) =
      K.mul c (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l))
    rw [covRow_smul c a l]; unfold sub; lib_ring

theorem covPair_smul (c : R) : ∀ l : List (R × R), covPair K (l.map (smulY K c)) = K.mul c (covPair K l)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | a :: l => by
    show K.add (covRow K (smulY K c a) (l.map (smulY K c))) (covPair K (l.map (smulY K c))) =
      K.mul c (K.add (covRow K a l) (covPair K l))
    rw [covRow_smul K c a l, covPair_smul c l]; lib_ring

end LibCovBilin

#print axioms LibCovBilin.covPair_add
#print axioms LibCovBilin.covPair_smul

#print axioms LibCovBilin.covRow_add
#print axioms LibCovBilin.covRow_smul
