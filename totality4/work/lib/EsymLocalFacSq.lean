/-
  lib/EsymLocalFacSq.lean — T46 shared library: local-factor identities for squares (coefficients of
  Π(1 − x T), lib/EsymLocalFac.pf):
    pf_perm         permuted root lists have the same local factor
    pf_tensor_sq    L(A ⊗ A) = L(Sym^2 A) · L(Lambda^2 A)
    pf_sym2_app     L(Sym^2(A ⊕ B)) = L(Sym^2 A) · (L(A ⊗ B) · L(Sym^2 B))
    pf_sym2_tensor  L(Sym^2(A ⊗ B)) = L(Sym^2 A ⊗ Sym^2 B) · L(Lambda^2 A ⊗ Lambda^2 B)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSq2Tensor
import lib.EsymLocalFac

namespace LibEsymLocalFacSq
open DetChain LibNewton LibEsymProdL LibEsymSym2Alt2 LibEsymSq2App LibEsymSq2Tensor LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

theorem pf_perm {A B : List V} (h : List.Perm A B) (k : Nat) : pf K A k = pf K B k :=
  pf_ee K (LibSymPerm.esym_perm K h) k

theorem pf_tensor_sq (A : List V) (k : Nat) :
    pf K (prodList K A A) k = cv K (pf K (sym2L K A)) (pf K (alt2L K A)) k := by
  rw [pf_perm K (tensor_sq K A), pf_app]

theorem pf_sym2_app (A B : List V) (k : Nat) :
    pf K (sym2L K (A ++ B)) k
      = cv K (pf K (sym2L K A)) (cv K (pf K (prodList K A B)) (pf K (sym2L K B))) k := by
  rw [pf_perm K (sym2_app K B A), pf_app]
  exact cv_ext K k _ _ _ _ (fun _ => rfl) (fun j => pf_app K _ _ j)

theorem pf_sym2_tensor (A B : List V) (k : Nat) :
    pf K (sym2L K (prodList K A B)) k
      = cv K (pf K (prodList K (sym2L K A) (sym2L K B))) (pf K (prodList K (alt2L K A) (alt2L K B))) k := by
  rw [pf_perm K (sym2_tensor K B A), pf_app]
end

end LibEsymLocalFacSq

#print axioms LibEsymLocalFacSq.pf_perm
#print axioms LibEsymLocalFacSq.pf_tensor_sq
#print axioms LibEsymLocalFacSq.pf_sym2_app
#print axioms LibEsymLocalFacSq.pf_sym2_tensor
