/-
  lib/HeckeCassini.lean — T46 shared library, cycle 467 (G132): Cassini identity for Hecke sequences.

  Any commutative ring, u_k = (Pow2.uw t d k).1, u_{k−1} = (uw t d k).2:
    cassini_u    u_k² − u_{k−1} u_{k+1} = d^k
  (Chebyshev U: U_k² − U_{k−1}U_{k+1} = 1; determinant version for Hecke eigenvalues a_{p^k} — det A^k = d^k.)
  Lean 4 core only, no axioms.
-/
import lib.RepDet

namespace LibHeckeCassini
open DetChain LibRing LibPow2

variable {R : Type} (K : CRing R) (t d : R)

/-- **u_k² − u_{k−1}u_{k+1} = d^k.** -/
theorem cassini_u : ∀ k,
    K.add (K.mul (uw K t d k).1 (uw K t d k).1) (K.neg (K.mul (uw K t d k).2 (uw K t d (k + 1)).1)) = pw K d k
  | 0 => by show K.add (K.mul K.one K.one) (K.neg (K.mul K.zero (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))))) = K.one; lib_ring
  | k + 1 => by
    have ih := cassini_u k
    show K.add (K.mul (uw K t d (k + 1)).1 (uw K t d (k + 1)).1)
        (K.neg (K.mul (uw K t d k).1 (K.add (K.mul t (uw K t d (k + 1)).1) (K.neg (K.mul d (uw K t d k).1))))) = K.mul (pw K d k) d
    rw [← ih]
    show K.add (K.mul (K.add (K.mul t (uw K t d k).1) (K.neg (K.mul d (uw K t d k).2))) (K.add (K.mul t (uw K t d k).1) (K.neg (K.mul d (uw K t d k).2))))
        (K.neg (K.mul (uw K t d k).1 (K.add (K.mul t (K.add (K.mul t (uw K t d k).1) (K.neg (K.mul d (uw K t d k).2)))) (K.neg (K.mul d (uw K t d k).1)))))
      = K.mul (K.add (K.mul (uw K t d k).1 (uw K t d k).1) (K.neg (K.mul (uw K t d k).2 (K.add (K.mul t (uw K t d k).1) (K.neg (K.mul d (uw K t d k).2)))))) d
    generalize (uw K t d k).1 = U
    generalize (uw K t d k).2 = V
    lib_ring

end LibHeckeCassini

#print axioms LibHeckeCassini.cassini_u
