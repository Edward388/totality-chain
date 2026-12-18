/-
  lib/EsymSq2App.lean — T46 shared library: symmetric and exterior squares of a direct sum of root lists,
    Sym^2(A ⊕ B) ~ Sym^2 A ⊕ (A ⊗ B) ⊕ Sym^2 B,      Lambda^2(A ⊕ B) ~ Lambda^2 A ⊕ (A ⊗ B) ⊕ Lambda^2 B.
    mid_swap    A ++ (B ++ (C ++ D)) ~ A ++ (C ++ (B ++ D))
    sym2_app    the first permutation
    alt2_app    the second permutation
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSym2Alt2
import lib.EsymPermCG

namespace LibEsymSq2App
open DetChain LibRing LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymSym2Alt2

section
variable {V : Type} (K : CRing V)

theorem mid_swap (A B C D : List V) : List.Perm (A ++ (B ++ (C ++ D))) (A ++ (C ++ (B ++ D))) := by
  refine perm_app_left' A ?_
  rw [← app_assoc', ← app_assoc']
  exact perm_app_right' D (perm_app_comm' B C)

/-- **Sym^2(A ⊕ B) ~ Sym^2 A ⊕ A ⊗ B ⊕ Sym^2 B.** -/
theorem sym2_app (B : List V) : ∀ A : List V,
    List.Perm (sym2L K (A ++ B)) (sym2L K A ++ (prodList K A B ++ sym2L K B))
  | [] => perm_refl' _
  | x :: A => by
    show List.Perm (K.mul x x :: ((A ++ B).map (K.mul x) ++ sym2L K (A ++ B)))
      (K.mul x x :: ((A.map (K.mul x) ++ sym2L K A) ++ ((B.map (K.mul x) ++ prodList K A B) ++ sym2L K B)))
    refine List.Perm.cons _ ?_
    rw [map_app', app_assoc', app_assoc', app_assoc']
    refine List.Perm.trans (perm_app_left' _ (perm_app_left' _ (sym2_app B A))) ?_
    exact mid_swap _ _ _ _

/-- **Lambda^2(A ⊕ B) ~ Lambda^2 A ⊕ A ⊗ B ⊕ Lambda^2 B.** -/
theorem alt2_app (B : List V) : ∀ A : List V,
    List.Perm (alt2L K (A ++ B)) (alt2L K A ++ (prodList K A B ++ alt2L K B))
  | [] => perm_refl' _
  | x :: A => by
    show List.Perm ((A ++ B).map (K.mul x) ++ alt2L K (A ++ B))
      ((A.map (K.mul x) ++ alt2L K A) ++ ((B.map (K.mul x) ++ prodList K A B) ++ alt2L K B))
    rw [map_app', app_assoc', app_assoc', app_assoc']
    refine List.Perm.trans (perm_app_left' _ (perm_app_left' _ (alt2_app B A))) ?_
    exact mid_swap _ _ _ _
end

end LibEsymSq2App

#print axioms LibEsymSq2App.mid_swap
#print axioms LibEsymSq2App.sym2_app
#print axioms LibEsymSq2App.alt2_app
