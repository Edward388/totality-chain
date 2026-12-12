/-
  T330 piece 643. found/Pnp643 -- the stack loop on the computation tree with an explicit fuel
  (route W, algorithmic side: Pnp638 with the depth bound of Pnp642).

  Under the bounds Bnd of Pnp642, from an OK level call the stack loop with fuel m = t Q + 1 runs
  nd steps, returns cntQG for every choice of star sets, and nd is at most (t Q + 2) times the
  number of base calls cntQB with base value 1 (loop_fuel). Leaf values that agree on the leaves
  give the same tree value (tv_leaf), and the tree value at any fuel that reaches every leaf is the
  value cntQB (tv_cntQB).
    * tv_leaf, tv_cntQB, leaf_one, lv_cntQB, loop_fuel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp642
import found.Pnp639
import found.Pnp638

namespace Found.Pnp643

open Found.Pnp383 (LC)
open Found.Pnp522 (cntN)
open Found.Pnp634 (cntQG)
open Found.Pnp635 (tv nd lvG iterG run_tree)
open Found.Pnp636 (FinT)
open Found.Pnp637 (ON lfO vO kidsO kids_ne)
open Found.Pnp638 (cntQB good_lvl tv_eq_fin cntQB_cnt)
open Found.Pnp639 (tv_mono tv_one)
open Found.Pnp642 (Bnd QQ fin_cnt)

/-- Leaf values that agree on the leaves give the same tree value. -/
theorem tv_leaf {α : Type} (lf : α -> Bool) (v v' : α -> Nat) (kids : α -> List α)
    (h : forall x, lf x = true -> v x = v' x) (m : Nat) (x : α) : tv lf v kids m x = tv lf v' kids m x :=
  Nat.le_antisymm (tv_mono lf v v' kids (fun y hy => Nat.le_of_eq (h y hy)) m x)
    (tv_mono lf v' v kids (fun y hy => Nat.le_of_eq (h y hy).symm) m x)

/-- At a fuel that reaches every leaf the tree value is cntQB. -/
theorem tv_cntQB (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (base : Nat -> LC -> Nat)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (m : Nat) (hm : FinT lfO (kidsO k fuel D ch) m (.lvl t b f n)) :
    tv lfO (vO base) (kidsO k fuel D ch) m (.lvl t b f n) = cntQB k fuel L D ch base t b f n := by
  have ⟨m0, h0, hv⟩ := good_lvl k fuel L D ch base t b f n
  rw [tv_eq_fin lfO (vO base) (kidsO k fuel D ch) m m0 _ hm h0, hv]

theorem leaf_one (x : ON) (h : lfO x = true) : vO (fun _ _ => 1) x = 1 := by
  cases x with
  | lvl t b f n => rfl
  | sq _ _ _ _ _ _ _ => cases h
  | pn _ _ _ _ _ _ _ _ _ => cases h
  | ts _ _ _ _ _ _ _ _ _ _ => cases h

/-- The leaves are the base calls. -/
theorem lv_cntQB (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool)
    (t : Nat) (b : Bool) (f : LC) (n : Nat) (m : Nat) (hm : FinT lfO (kidsO k fuel D ch) m (.lvl t b f n)) :
    lvG lfO (kidsO k fuel D ch) m (.lvl t b f n) = cntQB k fuel L D ch (fun _ _ => 1) t b f n := by
  rw [← tv_one lfO (kidsO k fuel D ch) m _ hm,
    tv_leaf lfO (fun _ => 1) (vO (fun _ _ => 1)) (kidsO k fuel D ch) (fun x hx => (leaf_one x hx).symm) m]
  exact tv_cntQB k fuel L D ch _ t b f n m hm

/-- The stack loop with the fuel t Q + 1: the count of the algorithm, after at most (t Q + 2) times the base
  calls steps. -/
theorem loop_fuel (k fuel : Nat) (L D : Nat -> Nat) (ch : Nat -> Bool -> LC -> Nat -> List Bool) (M H : Nat)
    (OK : Nat -> Bool -> LC -> Nat -> Prop) (hB : Bnd M H OK) (t : Nat) (b : Bool) (f : LC) (n : Nat)
    (hok : OK t b f n) :
    iterG lfO (vO (fun n f => cntN n [] f)) (kidsO k fuel D ch)
        (nd lfO (kidsO k fuel D ch) (t * QQ M fuel H + 1) (.lvl t b f n)) (0, [(t * QQ M fuel H + 1, .lvl t b f n)]) =
      (cntQG k fuel L D ch t b f n, []) /\
    nd lfO (kidsO k fuel D ch) (t * QQ M fuel H + 1) (.lvl t b f n) <=
      (t * QQ M fuel H + 1 + 1) * cntQB k fuel L D ch (fun _ _ => 1) t b f n := by
  have hF := fin_cnt k fuel D ch M H OK hB t b f n hok
  have ⟨r1, r2⟩ := run_tree lfO (vO (fun n f => cntN n [] f)) (kidsO k fuel D ch) (kids_ne k fuel D ch)
    (t * QQ M fuel H + 1) (.lvl t b f n)
  rw [tv_cntQB k fuel L D ch _ t b f n _ hF, cntQB_cnt] at r1
  rw [lv_cntQB k fuel L D ch t b f n _ hF] at r2
  exact ⟨r1, r2⟩

end Found.Pnp643

#print axioms Found.Pnp643.tv_leaf
#print axioms Found.Pnp643.tv_cntQB
#print axioms Found.Pnp643.leaf_one
#print axioms Found.Pnp643.lv_cntQB
#print axioms Found.Pnp643.loop_fuel
