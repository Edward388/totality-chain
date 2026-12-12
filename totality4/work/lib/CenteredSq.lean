/-
  lib/CenteredSq.lean — T46 shared library: the centred square sum (any commutative ring).

    psum2_affine   Σ (c x_i + d)² = c² p_2 + 2 c d p_1 + n d²
    centered_sq    Σ_i (n x_i − p_1)² = n · Σ_{i<j}(x_i − x_j)²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PairSqPerm

namespace LibCenteredSq
open DetChain LibRing LibNewton LibPsumVar

variable {R : Type} (K : CRing R)

theorem psum2_affine (c d : R) : ∀ l : List R,
    psum K (l.map (fun x => K.add (K.mul c x) d)) 2 =
      K.add (K.add (K.mul (K.mul c c) (psum K l 2)) (K.mul (K.add (K.mul c d) (K.mul c d)) (psum K l 1)))
        (K.mul (castN K l.length) (K.mul d d))
  | [] => by
    show K.zero = K.add (K.add (K.mul (K.mul c c) K.zero) (K.mul (K.add (K.mul c d) (K.mul c d)) K.zero)) (K.mul K.zero (K.mul d d))
    lib_ring
  | a :: l => by
    show K.add (K.mul (K.mul K.one (K.add (K.mul c a) d)) (K.add (K.mul c a) d))
        (psum K (l.map (fun x => K.add (K.mul c x) d)) 2) =
      K.add (K.add (K.mul (K.mul c c) (K.add (K.mul (K.mul K.one a) a) (psum K l 2)))
          (K.mul (K.add (K.mul c d) (K.mul c d)) (K.add (K.mul K.one a) (psum K l 1))))
        (K.mul (K.add K.one (castN K l.length)) (K.mul d d))
    rw [psum2_affine c d l]; lib_ring

theorem centered_sq (l : List R) :
    psum K (l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))) 2 =
      K.mul (castN K l.length) (pairSq K l) := by
  rw [psum2_affine K, LibPairSqPerm.pairSq_eq K l]; lib_ring

end LibCenteredSq

#print axioms LibCenteredSq.psum2_affine
#print axioms LibCenteredSq.centered_sq
