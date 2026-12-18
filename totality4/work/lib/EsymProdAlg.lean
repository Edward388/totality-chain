/-
  lib/EsymProdAlg.lean — T46 shared library: the algebra of root lists up to "same elementary symmetric sums"
  (the relation ee of lib/EsymPieri), as needed for the general Clebsch-Gordan rule.
    app_assoc', map_app'   append is associative, map distributes over append (own proofs, no core lemma)
    ee_comm                A ++ B and B ++ A have the same e_k
    ee_app_right, ee_app   ee is a congruence for append on both sides
    prod_app_left          prodList (A ++ B) M = prodList A M ++ prodList B M
    prod_app_right         prodList L (A ++ B) ~ prodList L A ++ prodList L B
    prod_map_right         prodList L (M scaled by c) = (prodList L M) scaled by c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymPieri

namespace LibEsymProdAlg
open DetChain LibRing LibNewton LibEsymProdL LibEsymPieri

section
variable {V : Type} (K : CRing V)

theorem app_assoc' : ∀ (A B C : List V), A ++ B ++ C = A ++ (B ++ C)
  | [], _, _ => rfl
  | x :: A, B, C => by
    show x :: (A ++ B ++ C) = x :: (A ++ (B ++ C))
    rw [app_assoc' A B C]

theorem app_nil' : ∀ (A : List V), A ++ [] = A
  | [] => rfl
  | x :: A => by show x :: (A ++ []) = x :: A; rw [app_nil' A]

theorem map_app' (f : V → V) : ∀ (A B : List V), (A ++ B).map f = A.map f ++ B.map f
  | [], _ => rfl
  | x :: A, B => by
    show f x :: (A ++ B).map f = f x :: (A.map f ++ B.map f)
    rw [map_app' f A B]

/-- **Swapping the two blocks of an append keeps every e_k.** -/
theorem ee_comm : ∀ (A B : List V), ee K (A ++ B) (B ++ A)
  | [], B => by rw [app_nil' B]; exact ee_refl K B
  | x :: A, B => ee_trans K (ee_cons K x (ee_comm A B)) (ee_middle K x A B)

theorem ee_app_right {A A' : List V} (B : List V) (h : ee K A A') : ee K (A ++ B) (A' ++ B) :=
  ee_trans K (ee_comm K A B) (ee_trans K (ee_app_left K B h) (ee_comm K B A'))

theorem ee_app {A A' B B' : List V} (hA : ee K A A') (hB : ee K B B') : ee K (A ++ B) (A' ++ B') :=
  ee_trans K (ee_app_right K B hA) (ee_app_left K A' hB)

theorem prod_app_left (M : List V) : ∀ (A B : List V),
    prodList K (A ++ B) M = prodList K A M ++ prodList K B M
  | [], _ => rfl
  | x :: A, B => by
    show M.map (K.mul x) ++ prodList K (A ++ B) M = M.map (K.mul x) ++ prodList K A M ++ prodList K B M
    rw [prod_app_left M A B, app_assoc']

/-- **The product list distributes over append in the second factor, up to ee.** -/
theorem prod_app_right (A B : List V) : ∀ L : List V,
    ee K (prodList K L (A ++ B)) (prodList K L A ++ prodList K L B)
  | [] => ee_refl K []
  | x :: L => by
    show ee K ((A ++ B).map (K.mul x) ++ prodList K L (A ++ B))
      (A.map (K.mul x) ++ prodList K L A ++ (B.map (K.mul x) ++ prodList K L B))
    rw [map_app' (K.mul x) A B, app_assoc', app_assoc']
    refine ee_app_left K _ ?_
    refine ee_trans K (ee_app_left K _ (prod_app_right A B L)) ?_
    rw [← app_assoc' (B.map (K.mul x)) (prodList K L A) (prodList K L B),
      ← app_assoc' (prodList K L A) (B.map (K.mul x)) (prodList K L B)]
    exact ee_app_right K _ (ee_comm K _ _)

theorem prod_map_right (c : V) (M : List V) : ∀ L : List V,
    prodList K L (M.map (K.mul c)) = (prodList K L M).map (K.mul c)
  | [] => rfl
  | x :: L => by
    show (M.map (K.mul c)).map (K.mul x) ++ prodList K L (M.map (K.mul c))
      = (M.map (K.mul x) ++ prodList K L M).map (K.mul c)
    rw [prod_map_right c M L, map_app']
    have h : ∀ N : List V, (N.map (K.mul c)).map (K.mul x) = (N.map (K.mul x)).map (K.mul c) := by
      intro N
      induction N with
      | nil => rfl
      | cons y N ih =>
        show K.mul x (K.mul c y) :: (N.map (K.mul c)).map (K.mul x)
          = K.mul c (K.mul x y) :: (N.map (K.mul x)).map (K.mul c)
        rw [ih, show K.mul x (K.mul c y) = K.mul c (K.mul x y) from by lib_ring]
    rw [h M]
end

end LibEsymProdAlg

#print axioms LibEsymProdAlg.app_assoc'
#print axioms LibEsymProdAlg.app_nil'
#print axioms LibEsymProdAlg.map_app'
#print axioms LibEsymProdAlg.ee_comm
#print axioms LibEsymProdAlg.ee_app_right
#print axioms LibEsymProdAlg.ee_app
#print axioms LibEsymProdAlg.prod_app_left
#print axioms LibEsymProdAlg.prod_app_right
#print axioms LibEsymProdAlg.prod_map_right
