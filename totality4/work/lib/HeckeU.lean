/-
  lib/HeckeU.lean — T46 shared library, cycle 441 (G111): u_{m+n} = u_m u_n − d u_{m−1} u_{n−1}.

  Any commutative ring, u_k = (Pow2.uw t d k).1, u_{k−1} = (uw t d k).2 (u_{−1} = 0):
    u_add    u_{m+n} = u_m u_n − d u_{m−1} u_{n−1}
  (Addition formula for Hecke eigenvalues a_{p^k} = p^{k(w−1)/2}·u_k; Chebyshev U: U_{m+n} = U_mU_n − U_{m−1}U_{n−1}.)
  (Two-step induction on n, u_{k+2} = t u_{k+1} − d u_k.)
  Lean 4 core only, no axioms.
-/
import lib.Kron

namespace LibHeckeU
open DetChain LibRing LibPow2

variable {R : Type} (K : CRing R) (t d : R)

theorem u_add_aux (m : Nat) : ∀ n,
    (uw K t d (m + n)).1 = K.add (K.mul (uw K t d m).1 (uw K t d n).1) (K.neg (K.mul d (K.mul (uw K t d m).2 (uw K t d n).2)))
    ∧ (uw K t d (m + n + 1)).1 = K.add (K.mul (uw K t d m).1 (uw K t d (n + 1)).1) (K.neg (K.mul d (K.mul (uw K t d m).2 (uw K t d (n + 1)).2)))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show (uw K t d m).1 = K.add (K.mul (uw K t d m).1 K.one) (K.neg (K.mul d (K.mul (uw K t d m).2 K.zero))); lib_ring
    · show K.add (K.mul t (uw K t d m).1) (K.neg (K.mul d (uw K t d m).2))
        = K.add (K.mul (uw K t d m).1 (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d (K.mul (uw K t d m).2 K.one)))
      lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := u_add_aux m n
    refine ⟨h1, ?_⟩
    show K.add (K.mul t (uw K t d (m + n + 1)).1) (K.neg (K.mul d (uw K t d (m + n)).1)) = _
    rw [h0, h1]
    show _ = K.add (K.mul (uw K t d m).1 (K.add (K.mul t (uw K t d (n + 1)).1) (K.neg (K.mul d (uw K t d n).1))))
      (K.neg (K.mul d (K.mul (uw K t d m).2 (uw K t d (n + 1)).1)))
    show K.add (K.mul t (K.add (K.mul (uw K t d m).1 (uw K t d (n + 1)).1) (K.neg (K.mul d (K.mul (uw K t d m).2 (uw K t d n).1)))))
        (K.neg (K.mul d (K.add (K.mul (uw K t d m).1 (uw K t d n).1) (K.neg (K.mul d (K.mul (uw K t d m).2 (uw K t d n).2)))))) = _
    show _ = K.add (K.mul (uw K t d m).1 (K.add (K.mul t (uw K t d (n + 1)).1) (K.neg (K.mul d (uw K t d n).1))))
      (K.neg (K.mul d (K.mul (uw K t d m).2 (K.add (K.mul t (uw K t d n).1) (K.neg (K.mul d (uw K t d n).2))))))
    generalize (uw K t d (n + 1)).1 = A
    generalize (uw K t d n).1 = B
    generalize (uw K t d n).2 = C
    generalize (uw K t d m).1 = P
    generalize (uw K t d m).2 = Q
    lib_ring

/-- **u_{m+n} = u_m u_n − d u_{m−1} u_{n−1}.** -/
theorem u_add (m n : Nat) :
    (uw K t d (m + n)).1 = K.add (K.mul (uw K t d m).1 (uw K t d n).1) (K.neg (K.mul d (K.mul (uw K t d m).2 (uw K t d n).2))) :=
  (u_add_aux K t d m n).1

end LibHeckeU

#print axioms LibHeckeU.u_add

#print axioms LibHeckeU.u_add_aux
