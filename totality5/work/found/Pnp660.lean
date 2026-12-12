/-
  T330 piece 660. found/Pnp660 -- the size of the merged trees (route W, algorithmic side: the
  node counts of the two merged runs of Pnp659 within a constant times the work).

  The search tree of Pnp655 has the node count of Pnp607 (ndS_eq), at most twice the leaves lv
  (Pnp607.nd_lv). A node count with leaf weights is at most the node count plus the value with
  those weights (ndW_le). At every reached leaf of the computation tree, 1 plus the search nodes
  below it is at most twice the base cost costN (rootP_shape, rootQ_shape). So each merged run from an
  OKL level call has at most (t Q + 2) W + 2 W nodes, W = workQG (merged_nd), with
  Q = QQ M fuel N; this is the step count of the generic loop (Pnp635.run_tree).
    * ndL_kids, ndS_eq, ndC_root, e5, e6, ndW_le, rootP_shape, rootQ_shape, merged_nd.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp659
import lib.Semi

namespace Found.Pnp660

open Found.RootComp (CNF)
open Found.Pnp327 (lv uns firstOpen upd)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp526 (costN)
open Found.Pnp607 (Asg kids nd_lv)
open Found.Pnp634 (workQG)
open Found.Pnp635 (tvL tv nd)
open Found.Pnp636 (AllL FinT)
open Found.Pnp637 (ON lfO vO kidsO)
open Found.Pnp638 (cntQB_cost)
open Found.Pnp641 (AllK)
open Found.Pnp642 (QQ)
open Found.Pnp643 (tv_cntQB)
open Found.Pnp645 (InvF fin_cnt2)
open Found.Pnp646 (OKL bnd_layer)
open Found.Pnp647 (inv_kids cost_pos tv_monoI loop_work)
open Found.Pnp655 (lfU lfO1 kdO1 lfS vS kidsS)
open Found.Pnp656 (lfM kidsM ndW graft_nd tvL_map)
open Found.Pnp657 (tvL_add tv_add)
open Found.Pnp658 (SN lfC vSC kidsC rho0 rP rQ ndC_eq)
open Found.Pnp659 (rPO rQO nlO flO leaf_lvl inv_kidsL)

theorem ndL_kids (F : CNF) (t m : Nat) (H : forall r : Asg, nd (lfS F) (kidsS F) m (t, r) = Found.Pnp607.nd F t r) :
    forall (rho : Asg) (ls : Found.RootComp.Clause),
      tvL (nd (lfS F) (kidsS F) m) (kids t rho ls) = Found.Pnp607.ndW (Found.Pnp607.nd F t) rho ls
  | _, [] => rfl
  | rho, l :: ls => by
    show nd (lfS F) (kidsS F) m (t, upd rho l.2 l.1) + tvL (nd (lfS F) (kidsS F) m) (kids t (upd rho l.2 (!l.1)) ls) =
      Found.Pnp607.nd F t (upd rho l.2 l.1) + Found.Pnp607.ndW (Found.Pnp607.nd F t) (upd rho l.2 (!l.1)) ls
    rw [H, ndL_kids F t m H (upd rho l.2 (!l.1)) ls]

/-- The search tree has the node count of Pnp607. -/
theorem ndS_eq (F : CNF) : forall (t : Nat) (rho : Asg) (m : Nat), t + 1 <= m ->
    nd (lfS F) (kidsS F) m (t, rho) = Found.Pnp607.nd F t rho
  | _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | 0, _, _ + 1, _ => rfl
  | t + 1, rho, m + 1, h => by
    show (match lfO1 rho (firstOpen rho F) with
      | true => 1
      | false => 1 + tvL (nd (lfS F) (kidsS F) m) (kdO1 t rho (firstOpen rho F))) =
      (match firstOpen rho F with
      | none => 1
      | some C => 1 + Found.Pnp607.ndW (Found.Pnp607.nd F t) rho (uns rho C))
    cases e : firstOpen rho F with
    | none => rfl
    | some C =>
      show (match lfU (uns rho C) with
        | true => 1
        | false => 1 + tvL (nd (lfS F) (kidsS F) m) (kids t rho (uns rho C))) =
        1 + Found.Pnp607.ndW (Found.Pnp607.nd F t) rho (uns rho C)
      cases eu : uns rho C with
      | nil => rfl
      | cons l ls =>
        show 1 + tvL (nd (lfS F) (kidsS F) m) (kids t rho (l :: ls)) = 1 + Found.Pnp607.ndW (Found.Pnp607.nd F t) rho (l :: ls)
        rw [ndL_kids F t m (fun r => ndS_eq F t r m (Nat.le_of_succ_le_succ h)) rho (l :: ls)]

theorem ndC_root (F : CNF) (n t : Nat) (rho : Asg) (j : Nat) (h : t + 1 <= j) :
    nd lfC kidsC j (F, (n, (t, rho))) = Found.Pnp607.nd F t rho := by
  rw [ndC_eq]
  exact ndS_eq F t rho j h

theorem e5 (A B : Nat) : 1 + (A + B) = 1 + A + B := by lib_nat

theorem e6 (A : Nat) : 2 * A = A + A := by lib_nat

/-- A node count with leaf weights is at most the node count plus the weighted value. -/
theorem ndW_le {α : Type} (lf : α -> Bool) (kids : α -> List α) (w : α -> Nat) :
    forall (m : Nat) (x : α), ndW lf kids w m x <= nd lf kids m x + tv lf w kids m x
  | 0, _ => Nat.le_refl 1
  | m + 1, x => by
    show (match lf x with | true => w x | false => 1 + tvL (ndW lf kids w m) (kids x)) <=
      (match lf x with | true => 1 | false => 1 + tvL (nd lf kids m) (kids x)) +
      (match lf x with | true => w x | false => tvL (tv lf w kids m) (kids x))
    cases lf x with
    | true => exact Nat.le_add_left (w x) 1
    | false =>
      show 1 + tvL (ndW lf kids w m) (kids x) <= 1 + tvL (nd lf kids m) (kids x) + tvL (tv lf w kids m) (kids x)
      rw [<- e5, <- tvL_add]
      exact Nat.add_le_add_left (Found.Pnp639.tvL_le _ _ (fun y => ndW_le lf kids w m y) (kids x)) 1

theorem rootP_shape (M N : Nat) (x : ON) (px : InvF N (OKL M N) x) (hx : lfO x = true) :
    Exists fun F => Exists fun n => Exists fun t => rPO x = (F, (n, (t, rho0))) /\ t + 1 <= N + 2 /\
      Found.Pnp607.nd F t rho0 + 1 <= 2 * costN (nlO x) [] (flO x) := by
  have ⟨b, f, n, e⟩ := leaf_lvl x hx
  cases e
  have hN : n + 1 + 1 <= N + 2 := Nat.add_le_add_right px.2.2.2 2
  cases b with
  | true =>
    have ⟨D, eD⟩ := px.1
    cases eD
    exact ⟨_, n, n + 1, rfl, hN, Nat.le_trans (nd_lv _ _ _) (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))⟩
  | false =>
    have ⟨C, eC⟩ := px.1
    cases eC
    exact ⟨_, n, n + 1, rfl, hN, nd_lv _ _ _⟩

theorem rootQ_shape (M N : Nat) (x : ON) (px : InvF N (OKL M N) x) (hx : lfO x = true) :
    Exists fun F => Exists fun n => Exists fun t => rQO x = (F, (n, (t, rho0))) /\ t + 1 <= N + 2 /\
      Found.Pnp607.nd F t rho0 + 1 <= 2 * costN (nlO x) [] (flO x) := by
  have ⟨b, f, n, e⟩ := leaf_lvl x hx
  cases e
  have hN : n + 1 + 1 <= N + 2 := Nat.add_le_add_right px.2.2.2 2
  cases b with
  | true =>
    have ⟨D, eD⟩ := px.1
    cases eD
    exact ⟨_, n, n + 1, rfl, hN, Nat.le_trans (nd_lv _ _ _) (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))⟩
  | false =>
    have ⟨C, eC⟩ := px.1
    cases eC
    exact ⟨[], 0, 0, rfl, Nat.le_add_left 1 (N + 1), Nat.mul_le_mul_left 2 (cost_pos n false (.cnf C) px.1)⟩

/-- Each merged run from an OKL level call has at most (t Q + 2) W + 2 W nodes. -/
theorem merged_nd (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M N : Nat)
    (r : ON -> SN)
    (hr : forall x, InvF N (OKL M N) x -> lfO x = true ->
      Exists fun F => Exists fun n => Exists fun t => r x = (F, (n, (t, rho0))) /\ t + 1 <= N + 2 /\
        Found.Pnp607.nd F t rho0 + 1 <= 2 * costN (nlO x) [] (flO x))
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (hok : OKL M N t b f n) :
    nd (lfM lfC) (kidsM lfO (kidsO k fuel D ch) kidsC r) (t * QQ M fuel N + 1 + (N + 2)) (.inl (.lvl t b f n)) <=
      (t * QQ M fuel N + 1 + 1) * workQG k fuel L D ch t b f n +
        (workQG k fuel L D ch t b f n + workQG k fuel L D ch t b f n) := by
  have hF : FinT lfO (kidsO k fuel D ch) (t * QQ M fuel N + 1) (.lvl t b f n) :=
    fin_cnt2 k fuel D ch M N N (OKL M N) (bnd_layer M N) t b f n hok
  have px : InvF N (OKL M N) (.lvl t b f n) := hok
  have hk := inv_kidsL k fuel D ch M N
  have hst : forall y, InvF N (OKL M N) y -> lfO y = true -> forall j, N + 2 <= j ->
      nd lfC kidsC j (r y) = nd lfC kidsC (N + 2) (r y) := fun y py hy j hj => by
    have ⟨F, n', t', e, ht, _⟩ := hr y py hy
    rw [e, ndC_root F n' t' rho0 j (Nat.le_trans ht hj), ndC_root F n' t' rho0 (N + 2) ht]
  rw [graft_nd lfO (kidsO k fuel D ch) lfC kidsC r (fun y => nd lfC kidsC (N + 2) (r y)) (N + 2)
      (InvF N (OKL M N)) hk hst _ _ px hF]
  have hleaf : forall y, InvF N (OKL M N) y -> lfO y = true ->
      1 + nd lfC kidsC (N + 2) (r y) <=
        vO (fun n f => costN n [] f) y + vO (fun n f => costN n [] f) y := fun y py hy => by
    have ⟨F, n', t', e, ht, hb⟩ := hr y py hy
    have ⟨b', f', n'', ey⟩ := leaf_lvl y hy
    rw [e, ndC_root F n' t' rho0 (N + 2) ht, Nat.add_comm 1]
    have e2 : vO (fun n f => costN n [] f) y = costN (nlO y) [] (flO y) := by rw [ey]; rfl
    rw [e2]
    exact Nat.le_trans hb (Nat.le_of_eq (e6 _))
  have h1 := ndW_le lfO (kidsO k fuel D ch) (fun y => 1 + nd lfC kidsC (N + 2) (r y)) (t * QQ M fuel N + 1) (.lvl t b f n)
  have h2 := tv_monoI lfO _ (fun y => vO (fun n f => costN n [] f) y + vO (fun n f => costN n [] f) y) (kidsO k fuel D ch)
    (InvF N (OKL M N)) (inv_kids k fuel D ch M N) hleaf (t * QQ M fuel N + 1) (.lvl t b f n) px
  have h3 := tv_add lfO (kidsO k fuel D ch) (fun y => vO (fun n f => costN n [] f) y + vO (fun n f => costN n [] f) y)
    (vO (fun n f => costN n [] f)) (vO (fun n f => costN n [] f)) (InvF N (OKL M N)) hk (fun _ _ _ => rfl)
    (t * QQ M fuel N + 1) (.lvl t b f n) px
  have hW : tv lfO (vO (fun n f => costN n [] f)) (kidsO k fuel D ch) (t * QQ M fuel N + 1) (.lvl t b f n) =
      workQG k fuel L D ch t b f n := by
    rw [tv_cntQB k fuel L D ch _ t b f n _ hF, cntQB_cost]
  rw [h3, hW] at h2
  exact Nat.le_trans h1 (Nat.add_le_add (loop_work k fuel L D ch M N t b f n hok).2 h2)

end Found.Pnp660

#print axioms Found.Pnp660.ndL_kids
#print axioms Found.Pnp660.ndS_eq
#print axioms Found.Pnp660.ndC_root
#print axioms Found.Pnp660.e5
#print axioms Found.Pnp660.e6
#print axioms Found.Pnp660.ndW_le
#print axioms Found.Pnp660.rootP_shape
#print axioms Found.Pnp660.rootQ_shape
#print axioms Found.Pnp660.merged_nd
