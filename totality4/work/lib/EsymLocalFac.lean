/-
  lib/EsymLocalFac.lean — T46 shared library: local factors of root lists. The coefficient of T^k in
  Π_i (1 − x_i T) is pf L k = e_k(−L); appending lists multiplies local factors, and equal e_k gives equal local
  factors. With lib/EsymCGAll this turns the Clebsch-Gordan rule into a factorisation of local factors:
    L_p(Sym^(m+n) × Sym^n, T) = L_p(Sym^(m+2n), T) · L_p(det ⊗ (Sym^(m+n-1) × Sym^(n-1)), T)   (as coefficients)
    pf          pf L k = e_k(L scaled by −1)
    pf_val      pf L k = (−1)^k e_k(L)
    pf_app      pf (A ++ B) = pf A * pf B         (Cauchy product of coefficient sequences)
    pf_ee       equal e_k ⇒ equal local factors
    pf_cg       pf (Sym^(m+n) tensor Sym^n) = pf (cgl m n)
    pf_cgl_step pf (cgl m (n+1)) = pf (Sym^(m+2n+2)) * pf (det · cgl m n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymPlethClosed
import lib.EsymApp

namespace LibEsymLocalFac
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPieri LibEsymProdAlg LibEsymCGAll

section
variable {V : Type} (K : CRing V)

/-- Coefficient of T^k in Π (1 − x_i T). -/
def pf (L : List V) (k : Nat) : V := esym K (L.map (K.mul (K.neg K.one))) k

theorem pf_val (L : List V) (k : Nat) :
    pf K L k = K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (esym K L k) :=
  LibTlatSymScale.esym_map_scale K (K.neg K.one) L k

/-- **Local factors multiply under append.** -/
theorem pf_app (A B : List V) (k : Nat) : pf K (A ++ B) k = cv K (pf K A) (pf K B) k := by
  show esym K ((A ++ B).map (K.mul (K.neg K.one))) k = _
  rw [map_app']
  exact LibEsymApp.esym_app K _ _ k

theorem pf_ee {L L' : List V} (h : ee K L L') (k : Nat) : pf K L k = pf K L' k :=
  LibEsymPlethClosed.ee_map K (K.neg K.one) h k

variable (al be : V)

/-- **The local factor of Sym^(m+n) tensor Sym^n is that of the Clebsch-Gordan list.** -/
theorem pf_cg (n m k : Nat) :
    pf K (prodList K (rts K al be (m + n) 0) (rts K al be n 0)) k = pf K (cgl K al be m n) k :=
  pf_ee K (LibSymPerm.esym_perm K (cg_perm K al be n m)) k

/-- **One step of the factorisation: peel off L(Sym^(m+2n+2)).** -/
theorem pf_cgl_step (n m k : Nat) :
    pf K (cgl K al be m (n + 1)) k
      = cv K (pf K (rts K al be (m + n + n + 2) 0)) (pf K ((cgl K al be m n).map (K.mul (K.mul al be)))) k :=
  pf_app K _ _ k
end

end LibEsymLocalFac

#print axioms LibEsymLocalFac.pf_val
#print axioms LibEsymLocalFac.pf_app
#print axioms LibEsymLocalFac.pf_ee
#print axioms LibEsymLocalFac.pf_cg
#print axioms LibEsymLocalFac.pf_cgl_step
