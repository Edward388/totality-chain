/-
  lib/TlatSymSum.lean — T46 shared library: coefficients of a direct sum of representations and of a twist by a
  power of the determinant, for the root lists of lib/TlatSymEsym.
    esym_snoc_succ  e_{k+1}(L ++ [x]) = e_{k+1}(L) + x e_k(L)       (adding one root)
    esym_app_rts    e_k(rts m ++ rts n) = Σ_{i+j=k} e_i(rts m) e_j(rts n)   (lib/EsymApp.esym_app)
    esym_det_twist  e_k of the list scaled by d^j is (d^j)^k e_k      (Sym^m ⊗ det^j)
    esym_sym_det    e_{k+1}(rts m 0 ++ [d^j]) = e_{k+1} + d^j e_k     (Sym^m ⊕ det^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatRSFE
import lib.EsymApp
import lib.TlatSymScale

namespace LibTlatSymSum
open DetChain LibRing LibNewton LibEsymRevL LibTlatSymEsym

section
variable {V : Type} (K : CRing V)

/-- **Adding one root at the end.** -/
theorem esym_snoc_succ (x : V) (L : List V) (k : Nat) :
    esym K (L ++ [x]) (k + 1) = K.add (esym K L (k + 1)) (K.mul x (esym K L k)) := by
  rw [esym_snoc K x L (k + 1)]
  rfl

/-- **The coefficients of a direct sum.** -/
theorem esym_app_rts (al be : V) (m n k : Nat) :
    esym K (rts K al be m 0 ++ rts K al be n 0) k
      = cv K (esym K (rts K al be m 0)) (esym K (rts K al be n 0)) k :=
  LibEsymApp.esym_app K (rts K al be n 0) (rts K al be m 0) k

/-- **A twist by a power of the determinant.** -/
theorem esym_det_twist (al be : V) (m j k : Nat) :
    esym K ((rts K al be m 0).map (K.mul (LibTlatUpPow.pw K (K.mul al be) j))) k
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) j) k)
        (esym K (rts K al be m 0) k) :=
  LibTlatSymScale.esym_map_scale K (LibTlatUpPow.pw K (K.mul al be) j) (rts K al be m 0) k

/-- **Sym^m plus a one-dimensional det^j.** -/
theorem esym_sym_det (al be : V) (m j k : Nat) :
    esym K (rts K al be m 0 ++ [LibTlatUpPow.pw K (K.mul al be) j]) (k + 1)
      = K.add (esym K (rts K al be m 0) (k + 1))
        (K.mul (LibTlatUpPow.pw K (K.mul al be) j) (esym K (rts K al be m 0) k)) :=
  esym_snoc_succ K (LibTlatUpPow.pw K (K.mul al be) j) (rts K al be m 0) k
end

end LibTlatSymSum

#print axioms LibTlatSymSum.esym_snoc_succ
#print axioms LibTlatSymSum.esym_app_rts
#print axioms LibTlatSymSum.esym_det_twist
#print axioms LibTlatSymSum.esym_sym_det
