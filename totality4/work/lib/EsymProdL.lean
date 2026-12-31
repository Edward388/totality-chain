/-
  lib/EsymProdL.lean — T46 shared library: the list of all pairwise products of two lists (the root list of a tensor
  product) and its first elementary symmetric sum.
    len_app      (A ++ B).length = A.length + B.length      (proved here, not taken from core)
    prodList     all products x_i y_j, row by row
    prod_len     (prodList L M).length = L.length * M.length
    esym1_app    e_1(A ++ B) = e_1(A) + e_1(B)
    esym1_prod   e_1(prodList L M) = e_1(L) e_1(M)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymUp

namespace LibEsymProdL
open DetChain LibRing LibNewton

section
variable {V : Type} (K : CRing V)

theorem len_app : ∀ (A B : List V), (A ++ B).length = A.length + B.length
  | [], B => by
    show B.length = 0 + B.length
    rw [show 0 + B.length = B.length from by lib_nat]
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, show A.length + B.length + 1 = A.length + 1 + B.length from by lib_nat]

/-- All products x_i y_j, row by row. -/
def prodList : List V → List V → List V
  | [], _ => []
  | x :: L, M => M.map (K.mul x) ++ prodList L M

theorem map_len (c : V) : ∀ L : List V, (L.map (K.mul c)).length = L.length
  | [] => rfl
  | _ :: L => by
    show (L.map (K.mul c)).length + 1 = L.length + 1
    rw [map_len c L]

theorem prod_len : ∀ (L M : List V), (prodList K L M).length = L.length * M.length
  | [], M => by
    show 0 = 0 * M.length
    rw [show 0 * M.length = 0 from by lib_nat]
  | x :: L, M => by
    show (M.map (K.mul x) ++ prodList K L M).length = (L.length + 1) * M.length
    rw [len_app (M.map (K.mul x)) (prodList K L M), map_len K x M, prod_len L M,
      show (L.length + 1) * M.length = M.length + L.length * M.length from by lib_nat]

/-- **The first symmetric sum of a concatenation.** -/
theorem esym1_app : ∀ (A B : List V), esym K (A ++ B) 1 = K.add (esym K A 1) (esym K B 1)
  | [], B => by
    show esym K B 1 = K.add K.zero (esym K B 1)
    lib_ring
  | x :: A, B => by
    show K.add (esym K (A ++ B) 1) (K.mul x (esym K (A ++ B) 0))
      = K.add (K.add (esym K A 1) (K.mul x (esym K A 0))) (esym K B 1)
    rw [esym1_app A B, LibEsymRevL.esym_nil_zero K (A ++ B), LibEsymRevL.esym_nil_zero K A]
    lib_ring

/-- **The first symmetric sum of the product list.** -/
theorem esym1_prod : ∀ (L M : List V),
    esym K (prodList K L M) 1 = K.mul (esym K L 1) (esym K M 1)
  | [], M => by
    show K.zero = K.mul K.zero (esym K M 1)
    lib_ring
  | x :: L, M => by
    show esym K (M.map (K.mul x) ++ prodList K L M) 1
      = K.mul (K.add (esym K L 1) (K.mul x (esym K L 0))) (esym K M 1)
    rw [esym1_app K (M.map (K.mul x)) (prodList K L M), esym1_prod L M,
      LibTlatSymScale.esym_map_scale K x M 1, LibEsymRevL.esym_nil_zero K L]
    show K.add (K.mul (K.mul K.one x) (esym K M 1)) (K.mul (esym K L 1) (esym K M 1)) = _
    lib_ring
end

end LibEsymProdL

#print axioms LibEsymProdL.len_app
#print axioms LibEsymProdL.prod_len
#print axioms LibEsymProdL.esym1_app
#print axioms LibEsymProdL.esym1_prod

#print axioms LibEsymProdL.map_len
