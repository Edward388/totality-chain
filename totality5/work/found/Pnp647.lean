/-
  T330 piece 647. found/Pnp647 -- the steps of the stack loop against the work (route W,
  algorithmic side: the base calls are at most the work workQG of Pnp634).

  The branching search has at least one leaf (lvW_pos, lv_pos'), so the base cost Pnp526.costN is at
  least 1 on a DNF or a CNF (cost_pos). Leaf values that grow on the leaves satisfying a kept
  invariant give a tree value that grows below such a node (tv_monoI). Below an OKL level call
  every leaf is a level-0 call with Lay 0, a DNF or a CNF, so the base calls are at most the work
  (base_le_work), and the stack loop of Pnp646 takes at most (t Q + 2) times workQG steps
  (loop_work).
    * lvW_pos, lv_pos', cost_pos, allK_mono, tvL_monoI, tv_monoI, inv_kids, leaf_cost, base_le_work, loop_work.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp646

namespace Found.Pnp647

open Found.Pnp327 (lv lvW firstOpen uns upd)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp522 (cntN)
open Found.Pnp526 (costN)
open Found.Pnp634 (cntQG workQG)
open Found.Pnp635 (tvL tv nd lvG iterG)
open Found.Pnp636 (FinT)
open Found.Pnp637 (ON lfO vO kidsO)
open Found.Pnp638 (cntQB cntQB_cost)
open Found.Pnp641 (AllK)
open Found.Pnp642 (QQ)
open Found.Pnp643 (tv_cntQB lv_cntQB tv_leaf)
open Found.Pnp645 (InvF rank_drop2 fin_cnt2)
open Found.Pnp646 (OKL bnd_layer loop_layer)
open Found.Pnp639 (tv_one)

theorem lvW_pos (c : (Nat -> Option Bool) -> Nat) : forall (rho : Nat -> Option Bool) (C : Found.RootComp.Clause), 1 <= lvW c rho C
  | _, [] => Nat.le_refl 1
  | rho, l :: ls => Nat.le_trans (lvW_pos c (Found.Pnp327.upd rho l.2 (!l.1)) ls) (Nat.le_add_left _ _)

theorem lv_pos' (F : Found.RootComp.CNF) : forall (t : Nat) (rho : Nat -> Option Bool), 1 <= lv F t rho
  | 0, _ => Nat.le_refl 1
  | t + 1, rho => by
    show 1 <= (match firstOpen rho F with
      | none => 1
      | some C => lvW (lv F t) rho (uns rho C))
    cases firstOpen rho F with
    | none => exact Nat.le_refl 1
    | some C => exact lvW_pos _ rho _

/-- The base cost is at least 1 on a level-0 formula. -/
theorem cost_pos (n : Nat) (b : Bool) (f : LC) (h : Lay 0 b f) : 1 <= costN n [] f := by
  cases b with
  | true =>
    have ⟨D, e⟩ := h
    rw [e]
    exact Nat.le_trans (lv_pos' _ _ _) (Nat.le_add_right _ _)
  | false =>
    have ⟨C, e⟩ := h
    rw [e]
    exact lv_pos' _ _ _

theorem allK_mono {α : Type} (P Q : α -> Prop) (h : forall y, P y -> Q y) (ys : List α) (hp : AllK P ys) : AllK Q ys :=
  fun y hy => h y (hp y hy)

theorem tvL_monoI {α : Type} (c c' : α -> Nat) (I : α -> Prop) (h : forall y, I y -> c y <= c' y) :
    forall ys : List α, AllK I ys -> tvL c ys <= tvL c' ys
  | [], _ => Nat.le_refl 0
  | y :: ys, hy => Nat.add_le_add (h y (hy y (List.Mem.head ys)))
      (tvL_monoI c c' I h ys (fun z hz => hy z (List.Mem.tail y hz)))

/-- Leaf values that grow on the leaves with a kept invariant give a tree value that grows. -/
theorem tv_monoI {α : Type} (lf : α -> Bool) (v v' : α -> Nat) (kids : α -> List α) (I : α -> Prop)
    (hI : forall x, I x -> lf x = false -> AllK I (kids x)) (hv : forall x, I x -> lf x = true -> v x <= v' x) :
    forall (m : Nat) (x : α), I x -> tv lf v kids m x <= tv lf v' kids m x
  | 0, _, _ => Nat.le_refl 0
  | m + 1, x, hx => by
    show (match lf x with | true => v x | false => tvL (tv lf v kids m) (kids x)) <=
      (match lf x with | true => v' x | false => tvL (tv lf v' kids m) (kids x))
    cases e : lf x with
    | true => exact hv x hx e
    | false => exact tvL_monoI _ _ I (fun y hy => tv_monoI lf v v' kids I hI hv m y hy) (kids x) (hI x hx e)

/-- The invariant is kept along the children. -/
theorem inv_kids (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M N : Nat) :
    forall x, InvF N (OKL M N) x -> lfO x = false -> AllK (InvF N (OKL M N)) (kidsO k fuel D ch x) :=
  fun x hx he => allK_mono _ _ (fun _ h => h.1) _ (rank_drop2 k fuel D ch M N N (OKL M N) (bnd_layer M N) x hx he)

theorem leaf_cost (M N : Nat) : forall x, InvF N (OKL M N) x -> lfO x = true ->
    vO (fun _ _ => 1) x <= vO (fun n f => costN n [] f) x
  | .lvl 0 b f n, hx, _ => cost_pos n b f hx.1
  | .lvl (_ + 1) _ _ _, _, e => by cases e
  | .sq _ _ _ _ _ _ _, _, e => by cases e
  | .pn _ _ _ _ _ _ _ _ _, _, e => by cases e
  | .ts _ _ _ _ _ _ _ _ _ _, _, e => by cases e

/-- Below an OKL level call the base calls are at most the work. -/
theorem base_le_work (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M N : Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (hok : OKL M N t b f n) :
    cntQB k fuel L D ch (fun _ _ => 1) t b f n <= workQG k fuel L D ch t b f n := by
  have hF := fin_cnt2 k fuel D ch M N N (OKL M N) (bnd_layer M N) t b f n hok
  rw [← tv_cntQB k fuel L D ch (fun _ _ => 1) t b f n _ hF, ← cntQB_cost,
    ← tv_cntQB k fuel L D ch (fun n f => costN n [] f) t b f n _ hF]
  exact tv_monoI lfO _ _ (kidsO k fuel D ch) (InvF N (OKL M N)) (inv_kids k fuel D ch M N) (leaf_cost M N) _ _ hok

/-- The stack loop from an OKL level call: the count, after at most (t Q + 2) times the work steps. -/
theorem loop_work (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M N : Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (hok : OKL M N t b f n) :
    iterG lfO (vO (fun n f => cntN n [] f)) (kidsO k fuel D ch)
        (nd lfO (kidsO k fuel D ch) (t * QQ M fuel N + 1) (.lvl t b f n)) (0, [(t * QQ M fuel N + 1, .lvl t b f n)]) =
      (cntQG k fuel L D ch t b f n, []) /\
    nd lfO (kidsO k fuel D ch) (t * QQ M fuel N + 1) (.lvl t b f n) <=
      (t * QQ M fuel N + 1 + 1) * workQG k fuel L D ch t b f n := by
  have ⟨r1, r2⟩ := loop_layer k fuel L D ch M N t b f n hok
  exact ⟨r1, Nat.le_trans r2 (Nat.mul_le_mul_left _ (base_le_work k fuel L D ch M N t b f n hok))⟩

end Found.Pnp647

#print axioms Found.Pnp647.lvW_pos
#print axioms Found.Pnp647.lv_pos'
#print axioms Found.Pnp647.cost_pos
#print axioms Found.Pnp647.allK_mono
#print axioms Found.Pnp647.tvL_monoI
#print axioms Found.Pnp647.tv_monoI
#print axioms Found.Pnp647.inv_kids
#print axioms Found.Pnp647.leaf_cost
#print axioms Found.Pnp647.base_le_work
#print axioms Found.Pnp647.loop_work
