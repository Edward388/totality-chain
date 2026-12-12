/-
  lib/SymPerm.lean — T46 shared library: symmetric sums are invariant under permutations of the list.

    esym_perm   l ~ l' ⇒ e_k(l) = e_k(l')
    hh_perm     l ~ l' ⇒ h_k(l) = h_k(l')
    psum_perm   l ~ l' ⇒ p_k(l) = p_k(l')
  (Induction on List.Perm.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonRevZ
import lib.HHSwap

namespace LibSymPerm
open DetChain LibRing LibNewton LibHDual LibNewtonRevZ LibHHSwap

variable {R : Type} (K : CRing R)

theorem esym_perm {l l' : List R} (h : List.Perm l l') : ∀ k, esym K l k = esym K l' k := by
  induction h with
  | nil => intro k; rfl
  | cons x _ ih => exact esym_cong K x _ _ ih
  | swap x y l => intro k; exact esym_swap K y x l k
  | trans _ _ ih1 ih2 => intro k; exact (ih1 k).trans (ih2 k)

theorem hh_perm {l l' : List R} (h : List.Perm l l') : ∀ k, hh K l k = hh K l' k := by
  induction h with
  | nil => intro k; rfl
  | cons x _ ih =>
    intro k
    show hstep K x (hh K _) k = hstep K x (hh K _) k
    induction k with
    | zero => exact ih 0
    | succ k ihk => show K.add _ (K.mul x _) = K.add _ (K.mul x _); rw [ih (k + 1), ihk]
  | swap x y l => intro k; exact hh_swap K y x l k
  | trans _ _ ih1 ih2 => intro k; exact (ih1 k).trans (ih2 k)

theorem psum_perm {l l' : List R} (h : List.Perm l l') (k : Nat) : psum K l k = psum K l' k := by
  induction h with
  | nil => rfl
  | cons x _ ih => show K.add _ _ = K.add _ _; rw [ih]
  | swap x y l => show K.add _ (K.add _ _) = K.add _ (K.add _ _); lib_ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end LibSymPerm

#print axioms LibSymPerm.esym_perm
#print axioms LibSymPerm.hh_perm
#print axioms LibSymPerm.psum_perm
