/-
  T330 piece 496. found/Pnp496 -- the number of leaves after conjoining a CNF (route W, algorithmic
  side: Impagliazzo, Matthews and Paturi 2012, Section 3; size bookkeeping of the next-level
  circuits).

  Conjoining into CNF leaves keeps the number of leaves of a layered circuit (lv_addC). Conjoining
  into a circuit with DNF leaves multiplies the number of leaves by at most |C| + 1 (lv_addD).
    * lvDL_app, addCO_map, lvDL_map, lv_addC, le_mul1, lv_addD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp493
import found.Pnp464
import lib.Semi
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp461
import found.Pnp487
import found.Pnp490

namespace Found.Pnp496

open Found.RootComp (CNF)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD lvDL)
open Found.Pnp461 (kd)
open Found.Pnp464 (len_app)
open Found.Pnp487 (addC addCO addCA)
open Found.Pnp490 (cDs addD)

theorem lvDL_app : forall l1 l2 : List LC, (lvDL (l1 ++ l2)).length = (lvDL l1).length + (lvDL l2).length
  | [], _ => (Nat.zero_add _).symm
  | f :: l1, l2 => by
    show (lvD f ++ lvDL (l1 ++ l2)).length = (lvD f ++ lvDL l1).length + (lvDL l2).length
    rw [len_app, len_app, lvDL_app l1 l2, Nat.add_assoc]

theorem addCO_map (C : CNF) : forall l : List LC, addCO C l = l.map (addC C)
  | [] => rfl
  | f :: l => congrArg (List.cons (addC C f)) (addCO_map C l)

theorem lvDL_map (h : LC -> LC) : forall l : List LC, (forall x, x ∈ l -> (lvD (h x)).length = (lvD x).length) ->
    (lvDL (l.map h)).length = (lvDL l).length
  | [], _ => rfl
  | f :: l, hx => by
    show (lvD (h f) ++ lvDL (l.map h)).length = (lvD f ++ lvDL l).length
    rw [len_app, len_app, hx f (List.Mem.head l), lvDL_map h l (fun y hy => hx y (List.Mem.tail f hy))]

/-- Conjoining into CNF leaves keeps the number of leaves. -/
theorem lv_addC (C : CNF) : forall (t : Nat) (b : Bool) (f : LC), Lay t b f -> (lvD (addC C f)).length = (lvD f).length
  | 0, true, f, h => by
    obtain ⟨D, e⟩ := h
    rw [e]
    rfl
  | 0, false, f, h => by
    obtain ⟨C', e⟩ := h
    rw [e]
    rfl
  | t + 1, true, f, h => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    show (lvDL (addCO C (g :: l))).length = (lvDL (g :: l)).length
    rw [addCO_map]
    exact lvDL_map _ _ (fun x hx => lv_addC C t false x (hl x hx))
  | t + 1, false, f, h => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    show (lvD (addC C g) ++ lvDL l).length = (lvD g ++ lvDL l).length
    rw [len_app, len_app, lv_addC C t true g (hl g (List.Mem.head l))]

theorem le_mul1 (n c : Nat) : n + c <= (n + 1) * (c + 1) := by
  have e : (n + 1) * (c + 1) = (n + c) + (n * c + 1) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem lvDL_cDs : forall C : CNF, (lvDL (cDs C)).length = C.length
  | [] => rfl
  | _ :: C => congrArg Nat.succ (lvDL_cDs C)

theorem lvDL_mapLe (h : LC -> LC) (c : Nat) : forall l : List LC,
    (forall x, x ∈ l -> (lvD (h x)).length <= (lvD x).length * (c + 1)) ->
    (lvDL (l.map h)).length <= (lvDL l).length * (c + 1)
  | [], _ => Nat.zero_le _
  | f :: l, hx => by
    show (lvD (h f) ++ lvDL (l.map h)).length <= (lvD f ++ lvDL l).length * (c + 1)
    rw [len_app, len_app]
    have e : forall a b : Nat, (a + b) * (c + 1) = a * (c + 1) + b * (c + 1) := fun a b => by lib_nat
    rw [e]
    exact Nat.add_le_add (hx f (List.Mem.head l)) (lvDL_mapLe h c l (fun y hy => hx y (List.Mem.tail f hy)))

/-- Conjoining into DNF leaves multiplies the number of leaves by at most |C| + 1. -/
theorem lv_addD (C : CNF) : forall (s : Nat) (b : Bool) (f : LC), Lay (s + 1) b f -> kd (s + 1) b = true ->
    (lvD (addD C (s + 1) f)).length <= (lvD f).length * (C.length + 1)
  | 0, false, f, h, _ => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    show (lvDL ((g :: l) ++ cDs C)).length <= (lvDL (g :: l)).length * (C.length + 1)
    rw [lvDL_app, lvDL_cDs]
    have h1 : (lvD g).length = 1 := by
      obtain ⟨D, eD⟩ := hl g (List.Mem.head l)
      rw [eD]
      rfl
    have e1 : (lvDL (g :: l)).length = (lvDL l).length + 1 := by
      show (lvD g ++ lvDL l).length = _
      rw [len_app, h1, Nat.add_comm]
    rw [e1]
    have e2 : (lvDL l).length + 1 + C.length = ((lvDL l).length + C.length) + 1 := Nat.add_right_comm _ _ _
    rw [e2]
    have e3 : ((lvDL l).length + 1) * (C.length + 1) = ((lvDL l).length * (C.length + 1) + C.length) + 1 := by
      lib_nat
    rw [e3]
    refine Nat.succ_le_succ (Nat.add_le_add_right ?_ _)
    have e4 : (lvDL l).length * (C.length + 1) = (lvDL l).length + (lvDL l).length * C.length := by lib_nat
    rw [e4]
    exact Nat.le_add_right _ _
  | s + 1, false, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    show (lvD (addD C (s + 1) g) ++ lvDL l).length <= (lvD g ++ lvDL l).length * (C.length + 1)
    rw [len_app, len_app]
    have e5 : forall a b : Nat, (a + b) * (C.length + 1) = a * (C.length + 1) + b * (C.length + 1) :=
      fun a b => by lib_nat
    rw [e5]
    refine Nat.add_le_add (lv_addD C s true g (hl g (List.Mem.head l)) hk) ?_
    have e6 : (lvDL l).length * (C.length + 1) = (lvDL l).length + (lvDL l).length * C.length := by lib_nat
    rw [e6]
    exact Nat.le_add_right _ _
  | 0, true, _, _, hk => nomatch hk
  | s + 1, true, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    show (lvDL ((g :: l).map (addD C (s + 1)))).length <= (lvDL (g :: l)).length * (C.length + 1)
    exact lvDL_mapLe _ _ (g :: l) (fun x hx => lv_addD C s false x (hl x hx) hk)

end Found.Pnp496

#print axioms Found.Pnp496.lvDL_app
#print axioms Found.Pnp496.addCO_map
#print axioms Found.Pnp496.lvDL_map
#print axioms Found.Pnp496.lv_addC
#print axioms Found.Pnp496.le_mul1
#print axioms Found.Pnp496.lvDL_cDs
#print axioms Found.Pnp496.lvDL_mapLe
#print axioms Found.Pnp496.lv_addD
