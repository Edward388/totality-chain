/-
  lib/PsumShift12.lean — T46 shared library: first and second power sums of a translated list (any commutative ring).

    psum1_shift   p_1(x + c) = p_1 + n c
    psum2_shift   p_2(x + c) = p_2 + 2 c p_1 + n c²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Newton

namespace LibPsumShift12
open DetChain LibRing LibNewton

variable {R : Type} (K : CRing R)

theorem psum1_shift (c : R) : ∀ l : List R,
    psum K (l.map (fun x => K.add x c)) 1 = K.add (psum K l 1) (K.mul (castN K l.length) c)
  | [] => by show K.zero = K.add K.zero (K.mul K.zero c); lib_ring
  | a :: l => by
    show K.add (K.mul K.one (K.add a c)) (psum K (l.map (fun x => K.add x c)) 1) =
      K.add (K.add (K.mul K.one a) (psum K l 1)) (K.mul (K.add K.one (castN K l.length)) c)
    rw [psum1_shift c l]; lib_ring

theorem psum2_shift (c : R) : ∀ l : List R,
    psum K (l.map (fun x => K.add x c)) 2 =
      K.add (K.add (psum K l 2) (K.mul (K.add c c) (psum K l 1))) (K.mul (castN K l.length) (K.mul c c))
  | [] => by show K.zero = K.add (K.add K.zero (K.mul (K.add c c) K.zero)) (K.mul K.zero (K.mul c c)); lib_ring
  | a :: l => by
    show K.add (K.mul (K.mul K.one (K.add a c)) (K.add a c)) (psum K (l.map (fun x => K.add x c)) 2) =
      K.add (K.add (K.add (K.mul (K.mul K.one a) a) (psum K l 2)) (K.mul (K.add c c) (K.add (K.mul K.one a) (psum K l 1))))
        (K.mul (K.add K.one (castN K l.length)) (K.mul c c))
    rw [psum2_shift c l]; lib_ring

end LibPsumShift12

#print axioms LibPsumShift12.psum1_shift
#print axioms LibPsumShift12.psum2_shift
