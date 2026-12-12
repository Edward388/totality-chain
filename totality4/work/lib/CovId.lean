/-
  lib/CovId.lean — T46 shared library: the covariance identity for a list of pairs (any commutative ring).

    sx, sy, sxy   Σ x_i,  Σ y_i,  Σ x_i y_i
    covRow, covPair   Σ_{b} (a.x − b.x)(a.y − b.y),  Σ_{i<j} (x_i − x_j)(y_i − y_j)
    covRow_eq     covRow a l = n a.x a.y − a.x Σy − a.y Σx + Σxy
    cov_id        n · Σxy = Σx · Σy + Σ_{i<j}(x_i − x_j)(y_i − y_j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Newton

namespace LibCovId
open DetChain LibRing

variable {R : Type} (K : CRing R)

def sx : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add p.1 (sx l)

def sy : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add p.2 (sy l)

def sxy : List (R × R) → R
  | [] => K.zero
  | p :: l => K.add (K.mul p.1 p.2) (sxy l)

def covRow (a : R × R) : List (R × R) → R
  | [] => K.zero
  | b :: l => K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow a l)

def covPair : List (R × R) → R
  | [] => K.zero
  | a :: l => K.add (covRow K a l) (covPair l)

theorem covRow_eq (a : R × R) : ∀ l : List (R × R), covRow K a l =
    K.add (K.add (K.mul (castN K l.length) (K.mul a.1 a.2)) (sxy K l))
      (K.neg (K.add (K.mul a.1 (sy K l)) (K.mul a.2 (sx K l))))
  | [] => by
    show K.zero = K.add (K.add (K.mul K.zero (K.mul a.1 a.2)) K.zero) (K.neg (K.add (K.mul a.1 K.zero) (K.mul a.2 K.zero)))
    lib_ring
  | b :: l => by
    show K.add (K.mul (sub K a.1 b.1) (sub K a.2 b.2)) (covRow K a l) =
      K.add (K.add (K.mul (K.add K.one (castN K l.length)) (K.mul a.1 a.2)) (K.add (K.mul b.1 b.2) (sxy K l)))
        (K.neg (K.add (K.mul a.1 (K.add b.2 (sy K l))) (K.mul a.2 (K.add b.1 (sx K l)))))
    rw [covRow_eq a l]; unfold sub; lib_ring

theorem cov_id : ∀ l : List (R × R),
    K.mul (castN K l.length) (sxy K l) = K.add (K.mul (sx K l) (sy K l)) (covPair K l)
  | [] => by show K.mul K.zero K.zero = K.add (K.mul K.zero K.zero) K.zero; lib_ring
  | a :: l => by
    show K.mul (K.add K.one (castN K l.length)) (K.add (K.mul a.1 a.2) (sxy K l)) =
      K.add (K.mul (K.add a.1 (sx K l)) (K.add a.2 (sy K l))) (K.add (covRow K a l) (covPair K l))
    have e : K.mul (K.add K.one (castN K l.length)) (K.add (K.mul a.1 a.2) (sxy K l)) =
        K.add (K.add (K.mul a.1 a.2) (sxy K l))
          (K.add (K.mul (castN K l.length) (K.mul a.1 a.2)) (K.mul (castN K l.length) (sxy K l))) := by lib_ring
    rw [e, cov_id l, covRow_eq K a l]; lib_ring

end LibCovId

#print axioms LibCovId.covRow_eq
#print axioms LibCovId.cov_id
