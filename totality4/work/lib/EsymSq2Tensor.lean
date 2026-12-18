/-
  lib/EsymSq2Tensor.lean — T46 shared library: symmetric and exterior squares of a tensor product of root lists,
    Sym^2(A ⊗ B) ~ Sym^2 A ⊗ Sym^2 B ⊕ Lambda^2 A ⊗ Lambda^2 B,
    Lambda^2(A ⊗ B) ~ Sym^2 A ⊗ Lambda^2 B ⊕ Lambda^2 A ⊗ Sym^2 B.
    prod_app_r     L ⊗ (A ++ B) ~ L ⊗ A ++ L ⊗ B
    mid_term       B·x ⊗ (A ⊗ B) ~ (A·x) ⊗ Sym^2 B ++ (A·x) ⊗ Lambda^2 B
    four_s, four_a rearrangements of five blocks
    sym2_tensor    the first permutation
    alt2_tensor    the second permutation
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSq2App
import lib.EsymSqTrace
import lib.EsymCGComm
import lib.EsymSymPowApp

namespace LibEsymSq2Tensor
open DetChain LibRing LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymSym2Alt2 LibEsymSq2App LibEsymSqTrace
  LibEsymCGComm LibEsymSymPowApp

section
variable {V : Type} (K : CRing V)

theorem prod_app_r (A B : List V) : ∀ L : List V,
    List.Perm (prodList K L (A ++ B)) (prodList K L A ++ prodList K L B)
  | [] => List.Perm.nil
  | x :: L => by
    show List.Perm ((A ++ B).map (K.mul x) ++ prodList K L (A ++ B))
      ((A.map (K.mul x) ++ prodList K L A) ++ (B.map (K.mul x) ++ prodList K L B))
    rw [map_app']
    exact List.Perm.trans (perm_app_left' _ (prod_app_r A B L)) (swap_mid _ _ _ _)

theorem mid_term (x : V) (A B : List V) :
    List.Perm (prodList K (B.map (K.mul x)) (prodList K A B))
      (prodList K (A.map (K.mul x)) (sym2L K B) ++ prodList K (A.map (K.mul x)) (alt2L K B)) := by
  rw [prod_map_left K x (prodList K A B) B, prod_map_left K x (sym2L K B) A, prod_map_left K x (alt2L K B) A,
    ← map_app']
  refine perm_map' _ ?_
  rw [← prod_assoc K A B B]
  refine List.Perm.trans (prod_perm_left K B (prod_comm_perm K A B)) ?_
  rw [prod_assoc K B B A]
  refine List.Perm.trans (prod_perm_right K (tensor_sq K B) A) ?_
  exact prod_app_r K _ _ A

theorem four_s (E P1 P2 Q1 Q2 : List V) :
    List.Perm (E ++ ((P1 ++ P2) ++ (Q1 ++ Q2))) ((E ++ (P1 ++ Q1)) ++ (P2 ++ Q2)) := by
  rw [app_assoc' E]; exact perm_app_left' E (swap_mid P1 P2 Q1 Q2)

theorem four_a (E P1 P2 R1 R2 : List V) :
    List.Perm (E ++ ((P1 ++ P2) ++ (R1 ++ R2))) ((E ++ (P2 ++ R1)) ++ (P1 ++ R2)) := by
  rw [app_assoc' E]
  exact perm_app_left' E (List.Perm.trans (perm_app_right' _ (perm_app_comm' P1 P2)) (swap_mid P2 P1 R1 R2))

/-- **Sym^2(A ⊗ B) ~ Sym^2 A ⊗ Sym^2 B ⊕ Lambda^2 A ⊗ Lambda^2 B.** -/
theorem sym2_tensor (B : List V) : ∀ A : List V,
    List.Perm (sym2L K (prodList K A B))
      (prodList K (sym2L K A) (sym2L K B) ++ prodList K (alt2L K A) (alt2L K B))
  | [] => List.Perm.nil
  | x :: A => by
    show List.Perm (sym2L K (B.map (K.mul x) ++ prodList K A B))
      (prodList K (K.mul x x :: (A.map (K.mul x) ++ sym2L K A)) (sym2L K B)
        ++ prodList K (A.map (K.mul x) ++ alt2L K A) (alt2L K B))
    refine List.Perm.trans (sym2_app K _ _) ?_
    rw [sym2_map]
    refine List.Perm.trans (perm_app_left' _ (perm_app_right' _ (mid_term K x A B))) ?_
    refine List.Perm.trans (perm_app_left' _ (perm_app_left' _ (sym2_tensor B A))) ?_
    show List.Perm _ (((sym2L K B).map (K.mul (K.mul x x)) ++ prodList K (A.map (K.mul x) ++ sym2L K A) (sym2L K B))
      ++ prodList K (A.map (K.mul x) ++ alt2L K A) (alt2L K B))
    rw [prod_app_left, prod_app_left]
    exact four_s _ _ _ _ _

/-- **Lambda^2(A ⊗ B) ~ Sym^2 A ⊗ Lambda^2 B ⊕ Lambda^2 A ⊗ Sym^2 B.** -/
theorem alt2_tensor (B : List V) : ∀ A : List V,
    List.Perm (alt2L K (prodList K A B))
      (prodList K (sym2L K A) (alt2L K B) ++ prodList K (alt2L K A) (sym2L K B))
  | [] => List.Perm.nil
  | x :: A => by
    show List.Perm (alt2L K (B.map (K.mul x) ++ prodList K A B))
      (prodList K (K.mul x x :: (A.map (K.mul x) ++ sym2L K A)) (alt2L K B)
        ++ prodList K (A.map (K.mul x) ++ alt2L K A) (sym2L K B))
    refine List.Perm.trans (alt2_app K _ _) ?_
    rw [alt2_map]
    refine List.Perm.trans (perm_app_left' _ (perm_app_right' _ (mid_term K x A B))) ?_
    refine List.Perm.trans (perm_app_left' _ (perm_app_left' _ (alt2_tensor B A))) ?_
    show List.Perm _ (((alt2L K B).map (K.mul (K.mul x x)) ++ prodList K (A.map (K.mul x) ++ sym2L K A) (alt2L K B))
      ++ prodList K (A.map (K.mul x) ++ alt2L K A) (sym2L K B))
    rw [prod_app_left, prod_app_left]
    exact four_a _ _ _ _ _
end

end LibEsymSq2Tensor

#print axioms LibEsymSq2Tensor.prod_app_r
#print axioms LibEsymSq2Tensor.mid_term
#print axioms LibEsymSq2Tensor.four_s
#print axioms LibEsymSq2Tensor.four_a
#print axioms LibEsymSq2Tensor.sym2_tensor
#print axioms LibEsymSq2Tensor.alt2_tensor
