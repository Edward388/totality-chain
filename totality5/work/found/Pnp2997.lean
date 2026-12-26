/-
  T330 piece 2997. found/Pnp2997 -- cell 3, step C3-7 (s3, TL5l): the table of window 4 as one TL term, read at a point.
  tableT L k = zetaT k (insT L k) has the leaf list of window 4's zeta (insL L k) as its meaning (den_table). A path p
  of a full tree of depth k = |p| points at the entry idxP p of the leaf list, read root first (get_lv), so the entry
  of the point x is the count of true AND terms of L at x, window 4's eval_all on the TL side (table_ok).
    * nthD, idxP, nth_app_lt, nth_app_add, idx_lt, get_lv, len_vf, tableT, den_table, table_ok.
  CIC dependence: none.
-/
import found.Pnp2996
namespace Found.Pnp2997
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2990
open Found.Pnp2994
open Found.Pnp2995
open Found.Pnp2996
open LibAccZetaTree (BT Full zeta zeroT incAt insL maskOf get)

/-- the entry at position i (0 past the end). -/
def nthD : List Nat -> Nat -> Nat
  | [], _ => 0
  | v :: _, 0 => v
  | _ :: l, i + 1 => nthD l i

/-- the position of a path, root first. -/
def idxP : List Bool -> Nat
  | [] => 0
  | false :: p => idxP p
  | true :: p => 2 ^ p.length + idxP p

theorem nth_app_lt : forall (A B : List Nat) (i : Nat), i < A.length -> nthD (A ++ B) i = nthD A i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nth_app_lt A B i (Nat.lt_of_succ_lt_succ h)

theorem nth_app_add : forall (A B : List Nat) (j : Nat), nthD (A ++ B) (A.length + j) = nthD B j
  | [], B, j => by
    show nthD B (0 + j) = nthD B j
    rw [Nat.zero_add]
  | _ :: A, B, j => by
    show nthD (_ :: (A ++ B)) ((A.length + 1) + j) = nthD B j
    rw [Found.Pnp2991.succ_add']
    exact nth_app_add A B j

theorem idx_lt : forall p : List Bool, idxP p < 2 ^ p.length
  | [] => Nat.lt_succ_self 0
  | false :: p => by
    show idxP p < 2 ^ (p.length + 1)
    rw [pow_succ2]
    exact Nat.lt_of_lt_of_le (idx_lt p) (Nat.le_add_right _ _)
  | true :: p => by
    show 2 ^ p.length + idxP p < 2 ^ (p.length + 1)
    rw [pow_succ2]
    exact Nat.add_lt_add_left (idx_lt p) _

/-- **a path reads the leaf list at its position.** -/
theorem get_lv : forall (k : Nat) (t : BT) (p : List Bool), Full k t -> p.length = k -> get t p = nthD (lv t) (idxP p)
  | 0, .leaf _, [], _, _ => rfl
  | 0, .leaf _, _ :: _, _, h => Nat.noConfusion h
  | 0, .node _ _, _, h, _ => nomatch h
  | _ + 1, .leaf _, _, h, _ => nomatch h
  | _ + 1, .node _ _, [], _, h => Nat.noConfusion h
  | k + 1, .node a b, false :: p, h, hp => by
    have hp' : p.length = k := Nat.succ.inj hp
    show get a p = nthD (lv a ++ lv b) (idxP p)
    have hl : idxP p < (lv a).length := by rw [len_lvP k a h.1, ← hp']; exact idx_lt p
    rw [nth_app_lt _ _ _ hl]
    exact get_lv k a p h.1 hp'
  | k + 1, .node a b, true :: p, h, hp => by
    have hp' : p.length = k := Nat.succ.inj hp
    show get b p = nthD (lv a ++ lv b) (2 ^ p.length + idxP p)
    have hl : 2 ^ p.length = (lv a).length := by rw [len_lvP k a h.1, hp']
    rw [hl, nth_app_add]
    exact get_lv k b p h.2 hp'

theorem len_vf (x : Nat -> Bool) : forall (i k : Nat), (LibAccLayerC.varsFrom x i k).length = k
  | _, 0 => rfl
  | i, k + 1 => congrArg Nat.succ (len_vf x (i + 1) k)

section
variable {G : List Ty}

/-- the table of window 4 as a TL term. -/
def tableT (L : Tm G (.list (.list .nat))) (k : Tm G .nat) : Tm G (.list .nat) := zetaT k (insT L k)

theorem den_table (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G) :
    den (tableT L k) r = lv (zeta (insL (den L r) (den k r))) :=
  den_zetaT k (insT L k) r _ (den k r) rfl (LibAccZetaTree.full_insL _ _)
    ((den_ins L k r).trans (lv_insL (den k r) (den L r)).symm)

/-- **the TL table at the point x holds the count of true AND terms.** -/
theorem table_ok (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G)
    (hL : LibAccZetaTree.AllVarsLt (den k r) (den L r)) (x : Nat -> Bool) :
    nthD (den (tableT L k) r) (idxP (LibAccLayerC.varsFrom x 0 (den k r))) = LibAccPolAnd.cntA x (den L r) := by
  rw [den_table]
  exact (get_lv (den k r) _ _ (LibAccZetaTree.full_zeta _ _ (LibAccZetaTree.full_insL _ _)) (len_vf x 0 (den k r))).symm.trans
    (LibAccZetaTree.eval_all (den k r) (den L r) hL x)

end

end Found.Pnp2997

#print axioms Found.Pnp2997.nth_app_lt
#print axioms Found.Pnp2997.nth_app_add
#print axioms Found.Pnp2997.idx_lt
#print axioms Found.Pnp2997.get_lv
#print axioms Found.Pnp2997.len_vf
#print axioms Found.Pnp2997.den_table
#print axioms Found.Pnp2997.table_ok
