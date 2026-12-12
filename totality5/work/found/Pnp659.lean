/-
  T330 piece 659. found/Pnp659 -- the counting algorithm and its base searches as one tree
  (route W, algorithmic side: the computation tree of Pnp637 grafted with the search tree of
  Pnp658, positive and negative runs).

  The level-0 leaves lvl 0 b f n of the computation tree get the root rP n [] f (positive run) or
  rQ n [] f (negative run) of the search tree (rPO, rQO). Below a level call with the layer
  predicate OKL M N, with fuel Mx = t (QQ M fuel N) + 1 for the computation tree and N + 2 for the
  searches, the value of the positive merged tree is the count cntQG plus the value of the
  negative merged tree (merged_count). So cntQG is computed by two runs of the generic tree loop
  and one binary subtraction, with no subtraction inside the trees.
    * nlO, flO, rPO, rQO;
    * leaf_lvl, inv_kidsL, leafP, leafQ, leaf_le, leaf_cnt, merged_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp658
import found.Pnp647

namespace Found.Pnp659

open Found.RootComp (CNF)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp522 (cntN vb_of_inS)
open Found.Pnp634 (cntQG)
open Found.Pnp635 (tv)
open Found.Pnp636 (AllL FinT)
open Found.Pnp637 (ON lfO vO kidsO)
open Found.Pnp638 (cntQB_cnt)
open Found.Pnp641 (allK_of)
open Found.Pnp642 (QQ)
open Found.Pnp643 (tv_leaf tv_cntQB)
open Found.Pnp645 (InvF fin_cnt2)
open Found.Pnp646 (OKL bnd_layer)
open Found.Pnp647 (inv_kids)
open Found.Pnp656 (lfM vM kidsM graft_tv)
open Found.Pnp657 (cntP cntQ cntQ_le tv_split)
open Found.Pnp658 (SN lfC vSC kidsC rP rQ rootP_val rootQ_val)

def nlO : ON -> Nat
  | .lvl _ _ _ n => n
  | .sq _ _ _ _ _ _ _ => 0
  | .pn _ _ _ _ _ _ _ _ _ => 0
  | .ts _ _ _ _ _ _ _ _ _ _ => 0

def flO : ON -> LC
  | .lvl _ _ f _ => f
  | .sq _ _ _ _ _ _ _ => .orL []
  | .pn _ _ _ _ _ _ _ _ _ => .orL []
  | .ts _ _ _ _ _ _ _ _ _ _ => .orL []

def rPO (x : ON) : SN := rP (nlO x) [] (flO x)
def rQO (x : ON) : SN := rQ (nlO x) [] (flO x)

/-- The leaves of the computation tree are the level-0 calls. -/
theorem leaf_lvl : forall x : ON, lfO x = true -> Exists fun b => Exists fun f => Exists fun n => x = .lvl 0 b f n
  | .lvl 0 b f n, _ => ⟨b, f, n, rfl⟩
  | .lvl (_ + 1) _ _ _, e => by cases e
  | .sq _ _ _ _ _ _ _, e => by cases e
  | .pn _ _ _ _ _ _ _ _ _, e => by cases e
  | .ts _ _ _ _ _ _ _ _ _ _, e => by cases e

theorem inv_kidsL (k fuel : Nat) (D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M N : Nat) :
    forall x, InvF N (OKL M N) x -> lfO x = false -> AllL (InvF N (OKL M N)) (kidsO k fuel D ch x) :=
  fun x hx he => allK_of _ _ (inv_kids k fuel D ch M N x hx he)

theorem leafP (M N : Nat) (x : ON) (px : InvF N (OKL M N) x) (hx : lfO x = true) (j : Nat) (hj : N + 2 <= j) :
    tv lfC vSC kidsC j (rPO x) = cntP (nlO x) [] (flO x) := by
  have ⟨b, f, n, e⟩ := leaf_lvl x hx
  cases e
  exact rootP_val n [] f j (Nat.le_trans (Nat.add_le_add_right px.2.2.2 2) hj)

theorem leafQ (M N : Nat) (x : ON) (px : InvF N (OKL M N) x) (hx : lfO x = true) (j : Nat) (hj : N + 2 <= j) :
    tv lfC vSC kidsC j (rQO x) = cntQ (nlO x) [] (flO x) := by
  have ⟨b, f, n, e⟩ := leaf_lvl x hx
  cases e
  exact rootQ_val n [] f j (Nat.le_trans (Nat.add_le_add_right px.2.2.2 2) hj)

theorem leaf_le (M N : Nat) (x : ON) (px : InvF N (OKL M N) x) (hx : lfO x = true) :
    cntQ (nlO x) [] (flO x) <= cntP (nlO x) [] (flO x) := by
  have ⟨b, f, n, e⟩ := leaf_lvl x hx
  cases e
  have hA : AllT (Found.Pnp391.InS (fun v => v < n)) f := px.2.1
  cases f with
  | dnf D =>
    exact cntQ_le n [] D (fun c hc => by cases hc)
      (fun t ht => vb_of_inS n t (hA D (List.Mem.head []) t ht))
  | cnf _ => exact Nat.zero_le _
  | orL _ => exact Nat.zero_le _
  | andL _ => exact Nat.zero_le _

theorem leaf_cnt (x : ON) (hx : lfO x = true) : cntN (nlO x) [] (flO x) = vO (fun n f => cntN n [] f) x := by
  have ⟨b, f, n, e⟩ := leaf_lvl x hx
  cases e
  rfl

/-- The positive merged run is the count plus the negative merged run. -/
theorem merged_count (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M N : Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (hok : OKL M N t b f n) :
    tv (lfM lfC) (vM vSC) (kidsM lfO (kidsO k fuel D ch) kidsC rPO) (t * QQ M fuel N + 1 + (N + 2)) (.inl (.lvl t b f n)) =
      cntQG k fuel L D ch t b f n +
      tv (lfM lfC) (vM vSC) (kidsM lfO (kidsO k fuel D ch) kidsC rQO) (t * QQ M fuel N + 1 + (N + 2)) (.inl (.lvl t b f n)) := by
  have hF : FinT lfO (kidsO k fuel D ch) (t * QQ M fuel N + 1) (.lvl t b f n) :=
    fin_cnt2 k fuel D ch M N N (OKL M N) (bnd_layer M N) t b f n hok
  have px : InvF N (OKL M N) (.lvl t b f n) := hok
  have hk := inv_kidsL k fuel D ch M N
  rw [graft_tv lfO (kidsO k fuel D ch) lfC vSC kidsC rPO (fun y => cntP (nlO y) [] (flO y)) (N + 2)
      (InvF N (OKL M N)) hk (fun y py hy j hj => leafP M N y py hy j hj) _ _ px hF,
    graft_tv lfO (kidsO k fuel D ch) lfC vSC kidsC rQO (fun y => cntQ (nlO y) [] (flO y)) (N + 2)
      (InvF N (OKL M N)) hk (fun y py hy j hj => leafQ M N y py hy j hj) _ _ px hF,
    tv_split lfO (kidsO k fuel D ch) nlO flO [] (InvF N (OKL M N)) hk (fun y py hy => leaf_le M N y py hy) _ _ px,
    tv_leaf lfO (fun y => cntN (nlO y) [] (flO y)) (vO (fun n f => cntN n [] f)) (kidsO k fuel D ch)
      (fun y hy => leaf_cnt y hy),
    tv_cntQB k fuel L D ch _ t b f n _ hF, cntQB_cnt]

end Found.Pnp659

#print axioms Found.Pnp659.leaf_lvl
#print axioms Found.Pnp659.inv_kidsL
#print axioms Found.Pnp659.leafP
#print axioms Found.Pnp659.leafQ
#print axioms Found.Pnp659.leaf_le
#print axioms Found.Pnp659.leaf_cnt
#print axioms Found.Pnp659.merged_count
