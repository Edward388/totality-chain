/-
  lib/CovApp.lean — T46 shared library: the pair covariance sum of a concatenation (any commutative ring).

    covRow_app    covRow a (l₁ ++ l₂) = covRow a l₁ + covRow a l₂
    crossCov      Σ_{a ∈ l₁, b ∈ l₂} (a.x − b.x)(a.y − b.y)
    covPair_app   covPair (l₁ ++ l₂) = covPair l₁ + covPair l₂ + crossCov l₂ l₁
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CovId

namespace LibCovApp
open DetChain LibRing LibCovId

variable {R : Type} (K : CRing R)

theorem covRow_app (a : R × R) (l2 : List (R × R)) : ∀ l1 : List (R × R),
    covRow K a (l1 ++ l2) = K.add (covRow K a l1) (covRow K a l2)
  | [] => by show covRow K a l2 = K.add K.zero (covRow K a l2); lib_ring
  | b :: l1 => by
    show K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a (l1 ++ l2)) =
      K.add (K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l1)) (covRow K a l2)
    rw [covRow_app a l2 l1]; lib_ring

def crossCov (l2 : List (R × R)) : List (R × R) → R
  | [] => K.zero
  | a :: l1 => K.add (covRow K a l2) (crossCov l2 l1)

theorem covPair_app (l2 : List (R × R)) : ∀ l1 : List (R × R),
    covPair K (l1 ++ l2) = K.add (K.add (covPair K l1) (covPair K l2)) (crossCov K l2 l1)
  | [] => by show covPair K l2 = K.add (K.add K.zero (covPair K l2)) K.zero; lib_ring
  | a :: l1 => by
    show K.add (covRow K a (l1 ++ l2)) (covPair K (l1 ++ l2)) =
      K.add (K.add (K.add (covRow K a l1) (covPair K l1)) (covPair K l2)) (K.add (covRow K a l2) (crossCov K l2 l1))
    rw [covRow_app K a l2 l1, covPair_app l2 l1]; lib_ring

end LibCovApp

#print axioms LibCovApp.covRow_app
#print axioms LibCovApp.covPair_app
