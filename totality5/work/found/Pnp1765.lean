/-
  T330 piece 1765. found/Pnp1765 -- bounded strong induction (route (a)-2, PNP_MAP note 91 progress 414,
  completeness step H6z-14b): the right side of ppst_acc (Pnp1553) asks the goal cell Qc j for every
  j < N + 1. The contrapositive soundness proves it in the order of j: at j the cells Qc j' of every
  j' < j are already there, so the skeleton of y is the true skeleton on the cone of j (PNP_MAP note 91
  progress 305, 306) and the honest cone string is accepted (chk_honC, Pnp1763). bnd_ind is this
  induction, by structural recursion on the bound (no well-founded recursion).

  ind_below, bnd_ind.
  Written with ASCII forms only. CIC dependence: none.
-/

namespace Found.Pnp1765

set_option autoImplicit false

theorem ind_below (M : Nat) (P : Nat -> Prop) (h : forall j, j < M -> (forall j', j' < j -> P j') -> P j) :
    forall n j, j < n -> j < M -> P j
  | 0, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | n + 1, j, hj, hM => h j hM (fun j' hj' =>
      ind_below M P h n j' (Nat.lt_of_lt_of_le hj' (Nat.le_of_lt_succ hj)) (Nat.lt_trans hj' hM))

theorem bnd_ind (M : Nat) (P : Nat -> Prop) (h : forall j, j < M -> (forall j', j' < j -> P j') -> P j) :
    forall j, j < M -> P j :=
  fun j hj => ind_below M P h (j + 1) j (Nat.lt_succ_self j) hj

end Found.Pnp1765

#print axioms Found.Pnp1765.ind_below
#print axioms Found.Pnp1765.bnd_ind
