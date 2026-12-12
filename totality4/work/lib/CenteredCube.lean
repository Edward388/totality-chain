/-
  lib/CenteredCube.lean — T46 shared library: the centred third moment (any commutative ring).

    psum3_affine    Σ (c x_i + d)³ = c³ p_3 + 3c²d p_2 + 3cd² p_1 + n d³
    centered_cube   Σ_i (n x_i − p_1)³ = n³ p_3 − 3n² p_1 p_2 + 2n p_1³
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Newton

namespace LibCenteredCube
open DetChain LibRing LibNewton

variable {R : Type} (K : CRing R)

def three : R := K.add K.one (K.add K.one K.one)

theorem psum3_affine (c d : R) : ∀ l : List R,
    psum K (l.map (fun x => K.add (K.mul c x) d)) 3 =
      K.add (K.add (K.add (K.mul (K.mul c (K.mul c c)) (psum K l 3))
        (K.mul (K.mul (three K) (K.mul (K.mul c c) d)) (psum K l 2)))
        (K.mul (K.mul (three K) (K.mul c (K.mul d d))) (psum K l 1)))
        (K.mul (castN K l.length) (K.mul d (K.mul d d)))
  | [] => by
    show K.zero = K.add (K.add (K.add (K.mul (K.mul c (K.mul c c)) K.zero)
        (K.mul (K.mul (three K) (K.mul (K.mul c c) d)) K.zero))
        (K.mul (K.mul (three K) (K.mul c (K.mul d d))) K.zero)) (K.mul K.zero (K.mul d (K.mul d d)))
    lib_ring
  | a :: l => by
    show K.add (K.mul (K.mul (K.mul K.one (K.add (K.mul c a) d)) (K.add (K.mul c a) d)) (K.add (K.mul c a) d))
        (psum K (l.map (fun x => K.add (K.mul c x) d)) 3) =
      K.add (K.add (K.add (K.mul (K.mul c (K.mul c c)) (K.add (K.mul (K.mul (K.mul K.one a) a) a) (psum K l 3)))
        (K.mul (K.mul (three K) (K.mul (K.mul c c) d)) (K.add (K.mul (K.mul K.one a) a) (psum K l 2))))
        (K.mul (K.mul (three K) (K.mul c (K.mul d d))) (K.add (K.mul K.one a) (psum K l 1))))
        (K.mul (K.add K.one (castN K l.length)) (K.mul d (K.mul d d)))
    rw [psum3_affine c d l]; unfold three; lib_ring

theorem centered_cube (l : List R) :
    psum K (l.map (fun x => K.add (K.mul (castN K l.length) x) (K.neg (psum K l 1)))) 3 =
      K.add (K.add (K.mul (K.mul (castN K l.length) (K.mul (castN K l.length) (castN K l.length))) (psum K l 3))
        (K.neg (K.mul (K.mul (three K) (K.mul (castN K l.length) (castN K l.length))) (K.mul (psum K l 1) (psum K l 2)))))
        (K.mul (K.add (castN K l.length) (castN K l.length)) (K.mul (psum K l 1) (K.mul (psum K l 1) (psum K l 1)))) := by
  rw [psum3_affine K]; unfold three; lib_ring

end LibCenteredCube

#print axioms LibCenteredCube.psum3_affine
#print axioms LibCenteredCube.centered_cube
