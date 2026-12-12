/-
  lib/PsumVar.lean — T46 shared library: the variance identity for power sums (any commutative ring).

    rowSq a l   = Σ_{b ∈ l} (a − b)²
    pairSq l    = Σ_{i<j} (x_i − x_j)²
    rowSq_eq    rowSq a l = n a² + p_2 − 2 a p_1
    psum_var    n · p_2 = p_1² + pairSq l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumBasic

namespace LibPsumVar
open DetChain LibRing LibNewton

variable {R : Type} (K : CRing R)

def rowSq (a : R) : List R → R
  | [] => K.zero
  | b :: l => K.add (K.mul (sub K a b) (sub K a b)) (rowSq a l)

def pairSq : List R → R
  | [] => K.zero
  | a :: l => K.add (rowSq K a l) (pairSq l)

theorem rowSq_eq (a : R) : ∀ l : List R, rowSq K a l =
    K.add (K.add (K.mul (castN K l.length) (K.mul a a)) (psum K l 2))
      (K.neg (K.add (K.mul a (psum K l 1)) (K.mul a (psum K l 1))))
  | [] => by
    show K.zero = K.add (K.add (K.mul K.zero (K.mul a a)) K.zero) (K.neg (K.add (K.mul a K.zero) (K.mul a K.zero)))
    lib_ring
  | b :: l => by
    show K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l) =
      K.add (K.add (K.mul (K.add K.one (castN K l.length)) (K.mul a a))
        (K.add (K.mul (K.mul K.one b) b) (psum K l 2)))
        (K.neg (K.add (K.mul a (K.add (K.mul K.one b) (psum K l 1))) (K.mul a (K.add (K.mul K.one b) (psum K l 1)))))
    rw [rowSq_eq a l]; unfold sub; lib_ring

theorem psum_var : ∀ l : List R,
    K.mul (castN K l.length) (psum K l 2) = K.add (K.mul (psum K l 1) (psum K l 1)) (pairSq K l)
  | [] => by
    show K.mul K.zero K.zero = K.add (K.mul K.zero K.zero) K.zero
    lib_ring
  | a :: l => by
    show K.mul (K.add K.one (castN K l.length)) (K.add (K.mul (K.mul K.one a) a) (psum K l 2)) =
      K.add (K.mul (K.add (K.mul K.one a) (psum K l 1)) (K.add (K.mul K.one a) (psum K l 1)))
        (K.add (rowSq K a l) (pairSq K l))
    have e1 : K.mul (K.add K.one (castN K l.length)) (K.add (K.mul (K.mul K.one a) a) (psum K l 2)) =
        K.add (K.add (K.mul (K.mul K.one a) a) (psum K l 2))
          (K.add (K.mul (castN K l.length) (K.mul a a)) (K.mul (castN K l.length) (psum K l 2))) := by lib_ring
    rw [e1, psum_var l, rowSq_eq K a l]; lib_ring

end LibPsumVar

#print axioms LibPsumVar.rowSq_eq
#print axioms LibPsumVar.psum_var
