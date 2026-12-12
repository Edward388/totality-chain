/-
  lib/PsumScale.lean — T46 shared library: scaling of power sums.

    psum_smul   p_k(c·x) = c^k p_k(x)            (LibNewtonLast.smul)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHScale
import lib.EsymRev

namespace LibPsumScale
open DetChain LibRing LibNewton LibNewtonLast LibEsymRev

variable {R : Type} (K : CRing R)

theorem psum_smul (c : R) (k : Nat) : ∀ l : List R, psum K (smul K c l) k = K.mul (pw K c k) (psum K l k)
  | [] => by show K.zero = K.mul _ K.zero; lib_ring
  | a :: l => by
    show K.add (pw K (K.mul c a) k) (psum K (smul K c l) k) = K.mul (pw K c k) (K.add (pw K a k) (psum K l k))
    rw [pw_mul2, psum_smul c k l]; lib_ring

end LibPsumScale

#print axioms LibPsumScale.psum_smul
