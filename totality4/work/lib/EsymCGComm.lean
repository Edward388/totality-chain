/-
  lib/EsymCGComm.lean — T46 shared library: the product list is commutative up to permutation, so the
  Clebsch-Gordan rule of lib/EsymCGAll holds with the factors in either order; and the size check of the
  Clebsch-Gordan list.
    prod_comm_perm   prodList L M ~ prodList M L
    cg_perm_rev      prodList (rts n 0) (rts (m+n) 0) ~ cgl m n
    cg_all_rev       the same for every elementary symmetric sum
    cgl_len          |cgl m n| = (m+n+1)(n+1)  (= |Sym^(m+n)| |Sym^n|)
    cg_square        Sym^n tensor Sym^n ~ cgl 0 n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymCGAll

namespace LibEsymCGComm
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibEsymPermCG LibEsymCGAll

section
variable {V : Type} (K : CRing V)

/-- **The product list is commutative up to a permutation.** -/
theorem prod_comm_perm (M : List V) : ∀ L : List V, List.Perm (prodList K L M) (prodList K M L)
  | [] => by
    show List.Perm [] (prodList K M [])
    have h : ∀ N : List V, prodList K N [] = [] := by
      intro N
      induction N with
      | nil => rfl
      | cons y N ih => show [] ++ prodList K N [] = []; rw [ih]; rfl
    rw [h M]
  | x :: L => List.Perm.trans (perm_app_left' (M.map (K.mul x)) (prod_comm_perm M L))
      (List.Perm.symm (prod_cons_right K x L M))

variable (al be : V)

theorem cg_perm_rev (n m : Nat) :
    List.Perm (prodList K (rts K al be n 0) (rts K al be (m + n) 0)) (cgl K al be m n) :=
  List.Perm.trans (prod_comm_perm K _ _) (cg_perm K al be n m)

theorem cg_all_rev (n m k : Nat) :
    esym K (prodList K (rts K al be n 0) (rts K al be (m + n) 0)) k = esym K (cgl K al be m n) k :=
  LibSymPerm.esym_perm K (cg_perm_rev K al be n m) k

theorem cgl_len : ∀ n m : Nat, (cgl K al be m n).length = (m + n + 1) * (n + 1)
  | 0, m => by
    show (rts K al be m 0).length = _
    rw [rts_len K al be m 0]; lib_nat
  | n + 1, m => by
    show (rts K al be (m + n + n + 2) 0 ++ (cgl K al be m n).map (K.mul (K.mul al be))).length = _
    rw [len_app, rts_len K al be, map_len K, cgl_len n m]; lib_nat

theorem cg_square (n : Nat) :
    List.Perm (prodList K (rts K al be n 0) (rts K al be n 0)) (cgl K al be 0 n) := by
  have h := cg_perm K al be n 0
  rw [show (0 : Nat) + n = n from by lib_nat] at h
  exact h
end

end LibEsymCGComm

#print axioms LibEsymCGComm.prod_comm_perm
#print axioms LibEsymCGComm.cg_perm_rev
#print axioms LibEsymCGComm.cg_all_rev
#print axioms LibEsymCGComm.cgl_len
#print axioms LibEsymCGComm.cg_square
