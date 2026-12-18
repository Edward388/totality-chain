/-
  lib/EsymSq2TensorTr.lean — T46 shared library: character identities for the squares of a tensor product,
    tr Sym^2(A ⊗ B) = tr Sym^2 A · tr Sym^2 B + tr Lambda^2 A · tr Lambda^2 B
    tr Lambda^2(A ⊗ B) = tr Sym^2 A · tr Lambda^2 B + tr Lambda^2 A · tr Sym^2 B
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSq2Tensor
import lib.EsymSymPowTr

namespace LibEsymSq2TensorTr
open DetChain LibRing LibEsymProdL LibEsymSym2Alt2 LibEsymSq2Tensor LibEsymSymPowH LibEsymSymPowTr

section
variable {V : Type} (K : CRing V)

theorem tr_sym2_tensor (A B : List V) :
    tr K (sym2L K (prodList K A B))
      = K.add (K.mul (tr K (sym2L K A)) (tr K (sym2L K B))) (K.mul (tr K (alt2L K A)) (tr K (alt2L K B))) := by
  rw [tr_perm K (sym2_tensor K B A), tr_app, tr_prod, tr_prod]

theorem tr_alt2_tensor (A B : List V) :
    tr K (alt2L K (prodList K A B))
      = K.add (K.mul (tr K (sym2L K A)) (tr K (alt2L K B))) (K.mul (tr K (alt2L K A)) (tr K (sym2L K B))) := by
  rw [tr_perm K (alt2_tensor K B A), tr_app, tr_prod, tr_prod]
end

end LibEsymSq2TensorTr

#print axioms LibEsymSq2TensorTr.tr_sym2_tensor
#print axioms LibEsymSq2TensorTr.tr_alt2_tensor
