/-
  lib/EsymSymPowApp.lean — T46 shared library: symmetric powers of a direct sum of root lists,
    Sym^k(L ⊕ M) = ⊕_(i+j=k) Sym^i L ⊗ Sym^j M      (as a permutation of root lists).
    cvl A B k      ⊕_(i+j=k) A i ⊗ B j  (recursion as in Newton.cv)
    swap_mid       (A ++ B) ++ (C ++ D) ~ (A ++ C) ++ (B ++ D)
    cvl_app_l      cvl (F ++ G) B ~ cvl F B ++ cvl G B
    cvl_map_l      cvl (F scaled by x) B = (cvl F B) scaled by x
    cvl_nil        cvl of an all-empty family is empty
    aux_perm       aux respects pointwise permutations
    aux_cvl        aux x (cvl A B) k ~ cvl (aux x A) B k
    symk_app       symk (L ++ M) k ~ cvl (symk L) (symk M) k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPowH

namespace LibEsymSymPowApp
open DetChain LibRing LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymSymPow

section
variable {V : Type} (K : CRing V)

def cvl (A B : Nat → List V) : Nat → List V
  | 0 => prodList K (A 0) (B 0)
  | k + 1 => prodList K (A 0) (B (k + 1)) ++ cvl (fun j => A (j + 1)) B k

theorem swap_mid (A B C D : List V) : List.Perm ((A ++ B) ++ (C ++ D)) ((A ++ C) ++ (B ++ D)) := by
  rw [app_assoc', app_assoc']
  refine perm_app_left' A ?_
  rw [← app_assoc', ← app_assoc']
  exact perm_app_right' D (perm_app_comm' B C)

theorem cvl_app_l (B : Nat → List V) : ∀ (k : Nat) (F G : Nat → List V),
    List.Perm (cvl K (fun j => F j ++ G j) B k) (cvl K F B k ++ cvl K G B k)
  | 0, F, G => by
    show List.Perm (prodList K (F 0 ++ G 0) (B 0)) _
    rw [prod_app_left]; exact perm_refl' _
  | k + 1, F, G => by
    show List.Perm (prodList K (F 0 ++ G 0) (B (k + 1)) ++ cvl K (fun j => F (j + 1) ++ G (j + 1)) B k)
      ((prodList K (F 0) (B (k + 1)) ++ cvl K (fun j => F (j + 1)) B k)
        ++ (prodList K (G 0) (B (k + 1)) ++ cvl K (fun j => G (j + 1)) B k))
    rw [prod_app_left]
    exact List.Perm.trans (perm_app_left' _ (cvl_app_l B k (fun j => F (j + 1)) (fun j => G (j + 1))))
      (swap_mid _ _ _ _)

theorem cvl_map_l (x : V) (B : Nat → List V) : ∀ (k : Nat) (F : Nat → List V),
    cvl K (fun j => (F j).map (K.mul x)) B k = (cvl K F B k).map (K.mul x)
  | 0, F => prod_map_left K x (B 0) (F 0)
  | k + 1, F => by
    show prodList K ((F 0).map (K.mul x)) (B (k + 1)) ++ cvl K (fun j => (F (j + 1)).map (K.mul x)) B k
      = (prodList K (F 0) (B (k + 1)) ++ cvl K (fun j => F (j + 1)) B k).map (K.mul x)
    rw [prod_map_left, cvl_map_l x B k (fun j => F (j + 1)), map_app']

theorem cvl_nil (B : Nat → List V) : ∀ (k : Nat) (F : Nat → List V), (∀ j, F j = []) → cvl K F B k = []
  | 0, F, h => by show prodList K (F 0) (B 0) = []; rw [h 0]; rfl
  | k + 1, F, h => by
    show prodList K (F 0) (B (k + 1)) ++ cvl K (fun j => F (j + 1)) B k = []
    rw [h 0, cvl_nil B k (fun j => F (j + 1)) (fun j => h (j + 1))]; rfl

theorem aux_perm (x : V) (g g' : Nat → List V) (h : ∀ j, List.Perm (g j) (g' j)) :
    ∀ k, List.Perm (aux K x g k) (aux K x g' k)
  | 0 => h 0
  | k + 1 => by
    show List.Perm ((aux K x g k).map (K.mul x) ++ g (k + 1)) ((aux K x g' k).map (K.mul x) ++ g' (k + 1))
    exact List.Perm.trans (perm_app_right' _ (perm_map' _ (aux_perm x g g' h k))) (perm_app_left' _ (h (k + 1)))

theorem aux_cvl (x : V) (B : Nat → List V) : ∀ (k : Nat) (A : Nat → List V),
    List.Perm (aux K x (cvl K A B) k) (cvl K (aux K x A) B k)
  | 0, A => perm_refl' _
  | k + 1, A => by
    show List.Perm ((aux K x (cvl K A B) k).map (K.mul x)
        ++ (prodList K (A 0) (B (k + 1)) ++ cvl K (fun j => A (j + 1)) B k))
      (prodList K (A 0) (B (k + 1)) ++ cvl K (fun j => (aux K x A j).map (K.mul x) ++ A (j + 1)) B k)
    refine List.Perm.trans (perm_app_right' _ (perm_map' _ (aux_cvl x B k A))) ?_
    refine List.Perm.trans ?_ (perm_app_left' _ (List.Perm.symm (cvl_app_l K B k _ _)))
    rw [cvl_map_l K x B k (aux K x A), ← app_assoc', ← app_assoc']
    exact perm_app_right' _ (perm_app_comm' _ _)

/-- **Sym^k(L ⊕ M) = ⊕_(i+j=k) Sym^i L ⊗ Sym^j M.** -/
theorem symk_app (M : List V) : ∀ (L : List V) (k : Nat),
    List.Perm (symk K (L ++ M) k) (cvl K (symk K L) (symk K M) k)
  | [], 0 => by
    show List.Perm (symk K M 0) (prodList K [K.one] (symk K M 0))
    show List.Perm _ ((symk K M 0).map (K.mul K.one) ++ [])
    rw [app_nil', map_one]
  | [], k + 1 => by
    show List.Perm (symk K M (k + 1)) ((symk K M (k + 1)).map (K.mul K.one) ++ []
      ++ cvl K (fun j => symk K [] (j + 1)) (symk K M) k)
    rw [app_nil', map_one, cvl_nil K (symk K M) k (fun j => symk K [] (j + 1)) (fun _ => rfl), app_nil']
  | x :: L, k => by
    show List.Perm (aux K x (symk K (L ++ M)) k) (cvl K (aux K x (symk K L)) (symk K M) k)
    exact List.Perm.trans (aux_perm K x _ _ (symk_app M L) k) (aux_cvl K x (symk K M) k (symk K L))
end

end LibEsymSymPowApp

#print axioms LibEsymSymPowApp.swap_mid
#print axioms LibEsymSymPowApp.cvl_app_l
#print axioms LibEsymSymPowApp.cvl_map_l
#print axioms LibEsymSymPowApp.cvl_nil
#print axioms LibEsymSymPowApp.aux_perm
#print axioms LibEsymSymPowApp.aux_cvl
#print axioms LibEsymSymPowApp.symk_app
