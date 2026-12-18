/-
  lib/EsymSymPowPerm.lean — T46 shared library: symmetric powers depend only on the multiset of roots.
    cvl_perm_l      pointwise permutations of the first family permute cvl
    peel            symk [x, y] (j+1) ~ x^(j+1) :: y · symk [x, y] j
    pair_swap       symk [x, y] j ~ symk [y, x] j
    symk_swap       symk (x :: y :: l) k ~ symk (y :: x :: l) k
    symk_perm       L ~ L'  ⇒  symk L k ~ symk L' k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPowApp

namespace LibEsymSymPowPerm
open DetChain LibRing LibEsymProdL LibEsymProdAlg LibEsymPermCG LibEsymCGAll LibEsymSymPow LibEsymSymPowApp

section
variable {V : Type} (K : CRing V)

theorem cvl_perm_l (B : Nat → List V) : ∀ (k : Nat) (A A' : Nat → List V), (∀ j, List.Perm (A j) (A' j)) →
    List.Perm (cvl K A B k) (cvl K A' B k)
  | 0, A, A', h => prod_perm_left K (B 0) (h 0)
  | k + 1, A, A', h => by
    show List.Perm (prodList K (A 0) (B (k + 1)) ++ cvl K (fun j => A (j + 1)) B k)
      (prodList K (A' 0) (B (k + 1)) ++ cvl K (fun j => A' (j + 1)) B k)
    exact List.Perm.trans (perm_app_right' _ (prod_perm_left K _ (h 0)))
      (perm_app_left' _ (cvl_perm_l B k _ _ (fun j => h (j + 1))))

theorem two_step (x y : V) (j : Nat) :
    symk K [x, y] (j + 1) = (symk K [x, y] j).map (K.mul x) ++ [LibTlatUpPow.pw K y (j + 1)] := by
  show (symk K [x, y] j).map (K.mul x) ++ symk K [y] (j + 1) = _
  rw [symk_single]

theorem peel (x y : V) : ∀ j : Nat, List.Perm (symk K [x, y] (j + 1))
    (LibTlatUpPow.pw K x (j + 1) :: (symk K [x, y] j).map (K.mul y))
  | 0 => by
    rw [two_step]
    show List.Perm [K.mul x K.one, K.mul K.one y] [K.mul K.one x, K.mul y K.one]
    rw [show K.mul x K.one = K.mul K.one x from by lib_ring, show K.mul K.one y = K.mul y K.one from by lib_ring]
  | j + 1 => by
    rw [two_step K x y (j + 1)]
    refine List.Perm.trans (perm_app_right' _ (perm_map' _ (peel x y j))) ?_
    rw [two_step K x y j, map_app']
    show List.Perm (K.mul x (LibTlatUpPow.pw K x (j + 1)) :: (((symk K [x, y] j).map (K.mul y)).map (K.mul x)
        ++ [LibTlatUpPow.pw K y (j + 1 + 1)]))
      (LibTlatUpPow.pw K x (j + 1 + 1) :: (((symk K [x, y] j).map (K.mul x)).map (K.mul y)
        ++ [K.mul y (LibTlatUpPow.pw K y (j + 1))]))
    rw [← map_mul_mul K, ← map_mul_mul K, map_c K (show K.mul x y = K.mul y x from by lib_ring),
      show K.mul x (LibTlatUpPow.pw K x (j + 1)) = LibTlatUpPow.pw K x (j + 1 + 1) from by
        show _ = K.mul (LibTlatUpPow.pw K x (j + 1)) x; lib_ring,
      show K.mul y (LibTlatUpPow.pw K y (j + 1)) = LibTlatUpPow.pw K y (j + 1 + 1) from by
        show _ = K.mul (LibTlatUpPow.pw K y (j + 1)) y; lib_ring]

theorem pair_swap (x y : V) : ∀ j : Nat, List.Perm (symk K [x, y] j) (symk K [y, x] j)
  | 0 => perm_refl' _
  | j + 1 => by
    rw [two_step K x y j]
    refine List.Perm.trans (perm_app_right' _ (perm_map' _ (pair_swap x y j))) ?_
    refine List.Perm.trans (perm_app_comm' _ _) ?_
    exact List.Perm.symm (peel K y x j)

theorem symk_swap (x y : V) (l : List V) (k : Nat) :
    List.Perm (symk K (x :: y :: l) k) (symk K (y :: x :: l) k) := by
  refine List.Perm.trans (symk_app K l [x, y] k) ?_
  refine List.Perm.trans (cvl_perm_l K (symk K l) k _ _ (pair_swap K x y)) ?_
  exact List.Perm.symm (symk_app K l [y, x] k)

/-- **Sym^k is a function of the multiset of roots.** -/
theorem symk_perm {L L' : List V} (h : List.Perm L L') : ∀ k, List.Perm (symk K L k) (symk K L' k) := by
  induction h with
  | nil => exact fun k => perm_refl' _
  | cons x _ ih => exact fun k => aux_perm K x _ _ ih k
  | swap x y l => exact fun k => symk_swap K y x l k
  | trans _ _ ih1 ih2 => exact fun k => List.Perm.trans (ih1 k) (ih2 k)
end

end LibEsymSymPowPerm

#print axioms LibEsymSymPowPerm.cvl_perm_l
#print axioms LibEsymSymPowPerm.two_step
#print axioms LibEsymSymPowPerm.peel
#print axioms LibEsymSymPowPerm.pair_swap
#print axioms LibEsymSymPowPerm.symk_swap
#print axioms LibEsymSymPowPerm.symk_perm
