/-
  lib/EsymAdams2.lean — T46 shared library: Adams operations against exterior and symmetric powers.
    psi_altk, psi_symk   psi^j (Lambda^k L) = Lambda^k (psi^j L),  psi^j (Sym^k L) = Sym^k (psi^j L)
    pj_altk_app          p_j(Lambda^k(A ⊕ B)) = Σ_(a+b=k) p_j(Lambda^a A) p_j(Lambda^b B)
    pj_symk_app          p_j(Sym^k(A ⊕ B))    = Σ_(a+b=k) p_j(Sym^a A) p_j(Sym^b B)
    psi_two              psi^j (A ⊗ [x, y]) = psi^j A ⊗ [x^j, y^j]
    pj_altk_two          p_j(Lambda^k(A ⊗ [x, y])) = Σ (x^j)^a (y^j)^b p_j(Lambda^a A) p_j(Lambda^b A)
    pj_symk_two          the same for Sym^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams
import lib.EsymSymKNewton
import lib.EsymTensorStd2

namespace LibEsymAdams2
open DetChain LibRing LibNewton LibHDual LibEsymProdL LibEsymSymPowH LibEsymAltKChar LibEsymSymPow LibEsymAltK
  LibEsymAdams

section
variable {V : Type} (K : CRing V)

theorem psi_altk (j : Nat) (L : List V) (k : Nat) : psi K j (altk K L k) = altk K (psi K j L) k :=
  (LibEsymAltKPow.altk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j) L k).symm

theorem psi_symk (j : Nat) (L : List V) (k : Nat) : psi K j (symk K L k) = symk K (psi K j L) k :=
  (LibEsymAltKPow.symk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j) L k).symm

/-- **p_j of Lambda^k of a direct sum.** -/
theorem pj_altk_app (A B : List V) (j k : Nat) :
    pj K (altk K (A ++ B) k) j = cv K (fun a => pj K (altk K A a) j) (fun b => pj K (altk K B b) j) k := by
  rw [← LibEsymAltKNewton.esym_pow, show (A ++ B).map (fun x => LibTlatUpPow.pw K x j) = psi K j A ++ psi K j B
    from psi_app K j A B, LibEsymApp.esym_app]
  exact cv_ext K k _ _ _ _ (fun a => LibEsymAltKNewton.esym_pow K A j a) (fun b => LibEsymAltKNewton.esym_pow K B j b)

/-- **p_j of Sym^k of a direct sum.** -/
theorem pj_symk_app (A B : List V) (j k : Nat) :
    pj K (symk K (A ++ B) k) j = cv K (fun a => pj K (symk K A a) j) (fun b => pj K (symk K B b) j) k := by
  rw [← LibEsymSymKNewton.hh_pow, show (A ++ B).map (fun x => LibTlatUpPow.pw K x j) = psi K j A ++ psi K j B
    from psi_app K j A B, LibEsymSymPowTr.hh_app]
  exact cv_ext K k _ _ _ _ (fun a => LibEsymSymKNewton.hh_pow K A j a) (fun b => LibEsymSymKNewton.hh_pow K B j b)

theorem psi_two (j : Nat) (x y : V) (A : List V) :
    psi K j (prodList K A [x, y]) = prodList K (psi K j A) [LibTlatUpPow.pw K x j, LibTlatUpPow.pw K y j] :=
  psi_prod K j [x, y] A

theorem pj_altk_two (x y : V) (A : List V) (j k : Nat) :
    pj K (altk K (prodList K A [x, y]) k) j
      = cv K (fun a => K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K x j) a) (pj K (altk K A a) j))
          (fun b => K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K y j) b) (pj K (altk K A b) j)) k := by
  rw [← LibEsymAltKNewton.esym_pow, show (prodList K A [x, y]).map (fun z => LibTlatUpPow.pw K z j)
      = prodList K (psi K j A) [LibTlatUpPow.pw K x j, LibTlatUpPow.pw K y j] from psi_two K j x y A,
    LibEsymTensorStd2.esym_two]
  exact cv_ext K k _ _ _ _ (fun a => by rw [← LibEsymAltKNewton.esym_pow]; rfl)
    (fun b => by rw [← LibEsymAltKNewton.esym_pow]; rfl)

theorem pj_symk_two (x y : V) (A : List V) (j k : Nat) :
    pj K (symk K (prodList K A [x, y]) k) j
      = cv K (fun a => K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K x j) a) (pj K (symk K A a) j))
          (fun b => K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K y j) b) (pj K (symk K A b) j)) k := by
  rw [← LibEsymSymKNewton.hh_pow, show (prodList K A [x, y]).map (fun z => LibTlatUpPow.pw K z j)
      = prodList K (psi K j A) [LibTlatUpPow.pw K x j, LibTlatUpPow.pw K y j] from psi_two K j x y A,
    LibEsymTensorStd2.hh_two]
  exact cv_ext K k _ _ _ _ (fun a => by rw [← LibEsymSymKNewton.hh_pow]; rfl)
    (fun b => by rw [← LibEsymSymKNewton.hh_pow]; rfl)
end

end LibEsymAdams2

#print axioms LibEsymAdams2.psi_altk
#print axioms LibEsymAdams2.psi_symk
#print axioms LibEsymAdams2.pj_altk_app
#print axioms LibEsymAdams2.pj_symk_app
#print axioms LibEsymAdams2.psi_two
#print axioms LibEsymAdams2.pj_altk_two
#print axioms LibEsymAdams2.pj_symk_two
