/-
  T330 piece 1732. found/Pnp1732 -- the cone gives the closure hypotheses (route (a)-2, PNP_MAP note 91
  progress 381, completeness step H6x-3): let J be the set of the J list of y (every J entry is on J,
  every block on J is a J entry), block 0 on J and the bad block j off J. With the item node list
  l = predL (coneL pr J j) (Pnp1731), where pr (w + 1) holds w and every set claim of a cone block names a
  predecessor in pr: the cone list has positive entries (cone_pos), every predecessor nthN l i of an
  item node is a J entry or an item node (cone_hP), every set claim names one (cone_hC), and no J entry
  is an item node (cone_hJ): the hypotheses hP, hC of no_cwhy_hon (Pnp1728) and hJ of no_vwhy_hon
  (Pnp1727).

  JRep, idx_of_mem, cone_pos, cone_hP, cone_hC, cone_hJ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1731
import found.Pnp1728

namespace Found.Pnp1732

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1281 (coneL)
open Found.Pnp1454 (ent)
open Found.Pnp1726 (nthN)
open Found.Pnp1728 (NodeIn)
open Found.Pnp1731 (predL AllPos)

/-- J is the set of the J list. -/
def JRep (xs : List (List Bool)) (k : Nat) (pj : List Bool) (W nJ : Nat) (J : Nat -> Bool) : Prop :=
  (forall u, J u = true -> Exists fun e => e < nJ /\ binV (ent xs k (binV pj) W 0 e) = u) /\
  (forall e, e < nJ -> J (binV (ent xs k (binV pj) W 0 e)) = true)

theorem idx_of_mem (x : Nat) : forall l : List Nat, x ∈ l -> Exists fun i => i < l.length /\ nthN l i = x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    | tail _ h' =>
      obtain ⟨i, hi, e⟩ := idx_of_mem x l h'
      exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩

theorem nth_mem : forall (l : List Nat) (i : Nat), i < l.length -> nthN l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, i + 1, h => List.Mem.tail _ (nth_mem l i (Nat.lt_of_succ_lt_succ h))

theorem pos_of (C : List Nat) (h : forall x, x ∈ C -> 0 < x) : AllPos C := by
  induction C with
  | nil => trivial
  | cons a l ih => exact ⟨h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))⟩

section
variable (xs : List (List Bool)) (k : Nat) (pj : List Bool) (W nJ : Nat) (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat)
  (hpr : forall j i, i ∈ pr j -> i < j) (hj : J j = false) (h0 : J 0 = true)

include hpr hj h0 in
theorem cone_pos : AllPos (coneL pr J j) := pos_of _ (fun x hx => by
  have o := (Found.Pnp1730.cone_closed pr J j hpr hj x hx).1
  cases x with
  | zero => rw [h0] at o; exact Bool.noConfusion o
  | succ _ => exact Nat.zero_lt_succ _)

include hpr hj h0 in
theorem nth_cone (i : Nat) (hi : i < (predL (coneL pr J j)).length) :
    nthN (predL (coneL pr J j)) i + 1 = nthN (coneL pr J j) i /\ i < (coneL pr J j).length := by
  rw [Found.Pnp1731.len_predL] at hi
  exact ⟨Found.Pnp1731.nth_predL _ i (cone_pos pr J j hpr hj h0) hi, hi⟩

include hpr hj h0 in
theorem node_in (hR : JRep xs k pj W nJ J) (u : Nat) (h : J u = true \/ u ∈ coneL pr J j) :
    NodeIn xs k pj W nJ (predL (coneL pr J j)) u := by
  cases h with
  | inl a => exact Or.inl (hR.1 u a)
  | inr a =>
    obtain ⟨i, hi, e⟩ := idx_of_mem u _ a
    have hi' : i < (predL (coneL pr J j)).length := by rw [Found.Pnp1731.len_predL]; exact hi
    exact Or.inr ⟨i, hi', (nth_cone pr J j hpr hj h0 i hi').1.trans e⟩

include hpr hj h0 in
theorem cone_hP (hR : JRep xs k pj W nJ J) (hp1 : forall w, w ∈ pr (w + 1)) (i : Nat)
    (hi : i < (predL (coneL pr J j)).length) :
    NodeIn xs k pj W nJ (predL (coneL pr J j)) (nthN (predL (coneL pr J j)) i) := by
  obtain ⟨e, hi2⟩ := nth_cone pr J j hpr hj h0 i hi
  have m := nth_mem _ i hi2
  have q := hp1 (nthN (predL (coneL pr J j)) i)
  rw [e] at q
  exact node_in xs k pj W nJ pr J j hpr hj h0 hR _ ((Found.Pnp1730.cone_closed pr J j hpr hj _ m).2 _ q)

include hpr hj h0 in
theorem cone_hC (hR : JRep xs k pj W nJ J) (v : Nat) (hv : v ∈ coneL pr J j) (u : List Bool)
    (hu : binV u ∈ pr v) : NodeIn xs k pj W nJ (predL (coneL pr J j)) (binV u) :=
  node_in xs k pj W nJ pr J j hpr hj h0 hR _ ((Found.Pnp1730.cone_closed pr J j hpr hj v hv).2 _ hu)

include hpr hj h0 in
theorem cone_hJ (hR : JRep xs k pj W nJ J) (i : Nat) (hi : i < (predL (coneL pr J j)).length) (e : Nat) (he : e < nJ) :
    binV (ent xs k (binV pj) W 0 e) ≠ nthN (predL (coneL pr J j)) i + 1 := by
  intro eq
  obtain ⟨n1, hi2⟩ := nth_cone pr J j hpr hj h0 i hi
  have t := hR.2 e he
  rw [eq, n1, (Found.Pnp1730.cone_closed pr J j hpr hj _ (nth_mem _ i hi2)).1] at t
  exact Bool.noConfusion t
end

end Found.Pnp1732

#print axioms Found.Pnp1732.idx_of_mem
#print axioms Found.Pnp1732.nth_mem
#print axioms Found.Pnp1732.pos_of
#print axioms Found.Pnp1732.cone_pos
#print axioms Found.Pnp1732.nth_cone
#print axioms Found.Pnp1732.node_in
#print axioms Found.Pnp1732.cone_hP
#print axioms Found.Pnp1732.cone_hC
#print axioms Found.Pnp1732.cone_hJ
