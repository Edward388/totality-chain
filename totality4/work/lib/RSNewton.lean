/-
  lib/RSNewton.lean — T46 shared library, cycle 714 (G594): Rankin–Selberg version of Newton's identities (any n, m, k).

    rs_newton   A, B upper triangular ⇒ Newton's identities between c_k of fl(A⊗B) and the traces tr((A⊗B)^i)
  Lean 4 core only, no axioms.
-/
import lib.NewtonTriAll

namespace LibRSNewton
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem rs_newton (k n m' : Nat) (A B : Nat → Nat → R) (hA : ∀ s t, t < s → A s t = K.zero) (hB : ∀ s t, t < s → B s t = K.zero) :
    LibNewton.cv K (LibNewtonTriAll.qT K (n * (m' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B)))
        (fun j => LibCharPolyC.c K j (n * (m' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B))) k
      = K.mul (castN K k) (LibCharPolyC.c K k (n * (m' + 1)) (LibKronDetGen.fl (m' + 1) (LibKron.kron K A B))) :=
  LibNewtonTriAll.newton_tri K k _ _ (LibKronCoef.kron_upper K m' A B hA hB)

end LibRSNewton

#print axioms LibRSNewton.rs_newton
