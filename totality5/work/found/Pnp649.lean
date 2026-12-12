/-
  T330 piece 649. found/Pnp649 -- the tree loop run on codes (route W, algorithmic side: Pnp648
  iterated).

  If Dom is kept by the children of inner nodes, one step of the tree loop keeps every stack node in
  Dom (dom_step), and j coded steps from the code of a state give the code of the state after j
  steps of Pnp635.iterG, with the binary accumulator holding its count (iter_code). With
  Pnp635.run_tree: from the code of the one-entry stack [(m, x)] with a = [], nd m x coded steps end
  on the empty stack with the tree value in binary, without high zeros (run_code).
    * mem_mapF, dom_app, dom_step, iter_shift, iter_code, run_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp648

namespace Found.Pnp649

open Found.Pnp4 (enc)
open Found.Owf215 (iterL)
open Found.Pnp611 (val)
open Found.Pnp635 (mapF stepG iterG tv nd run_tree)
open Found.Pnp648 (cS stG stepK step_code sg_leaf sg_inner)

theorem mem_mapF {α : Type} (m : Nat) : forall (ys : List α) (p : Nat × α), p ∈ mapF m ys -> p.2 ∈ ys
  | [], _, h => by cases h
  | y :: ys, p, h => by
    have h' : p ∈ (m, y) :: mapF m ys := h
    cases h' with
    | head => exact List.Mem.head ys
    | tail _ h'' => exact List.Mem.tail y (mem_mapF m ys p h'')

theorem dom_app {α : Type} (Dom : α -> Prop) : forall (A B : List (Nat × α)),
    (forall p, p ∈ A -> Dom p.2) -> (forall p, p ∈ B -> Dom p.2) -> forall p, p ∈ A ++ B -> Dom p.2
  | [], _, _, hB, p, h => hB p h
  | q :: A, B, hA, hB, p, h => by
    have h' : p ∈ q :: (A ++ B) := h
    cases h' with
    | head => exact hA q (List.Mem.head A)
    | tail _ h'' => exact dom_app Dom A B (fun r hr => hA r (List.Mem.tail q hr)) hB p h''

/-- One step keeps the stack nodes in Dom. -/
theorem dom_step {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (Dom : α -> Prop)
    (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y) (a : Nat) :
    forall S : List (Nat × α), (forall p, p ∈ S -> Dom p.2) -> forall p, p ∈ (stepG lf v kids a S).2 -> Dom p.2
  | [], _, _, h => by cases h
  | (0, x) :: S, hS, p, h => hS p (List.Mem.tail _ h)
  | (m + 1, x) :: S, hS, p, h => by
    cases e : lf x with
    | true =>
      rw [sg_leaf lf v kids a m x S e] at h
      exact hS p (List.Mem.tail _ h)
    | false =>
      rw [sg_inner lf v kids a m x S e] at h
      exact dom_app Dom _ S (fun q hq => hD x (hS (m + 1, x) (List.Mem.head S)) e q.2 (mem_mapF m (kids x) q hq))
        (fun q hq => hS q (List.Mem.tail _ hq)) p h

theorem iter_shift {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (i : Nat) (a : Nat)
    (S : List (Nat × α)) :
    iterG lf v kids i ((stepG lf v kids a S).1, (stepG lf v kids a S).2) = iterG lf v kids (i + 1) (a, S) := by
  rw [Nat.add_comm i 1, Found.Pnp635.iter_add lf v kids 1 (a, S) i]
  rfl

section
variable {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α) (cd : α -> List Bool)
  (lfB vB kB : List Bool -> List Bool) (d0 : List Bool) (Dom : α -> Prop)
  (hl : forall x, Dom x -> lfB (cd x) = Found.Pnp23.tr (Found.Owf305.bitv (lf x)))
  (hv : forall x, Dom x -> val (vB (cd x)) = v x)
  (hk : forall m x, Dom x -> kB (enc (Found.Pnp23.tr m) (cd x)) = Found.Pnp614.cList (cS cd) (mapF m (kids x)))
  (hD : forall x, Dom x -> lf x = false -> forall y, y ∈ kids x -> Dom y)
include hl hv hk hD

/-- j coded steps follow j steps of the tree loop. -/
theorem iter_code : forall (j : Nat) (a : List Bool) (S : List (Nat × α)), (forall p, p ∈ S -> Dom p.2) ->
    Exists fun a' => iterL (stepK lfB vB kB d0) j (stG cd a S) = stG cd a' (iterG lf v kids j (val a, S)).2 /\
      val a' = (iterG lf v kids j (val a, S)).1 /\ (forall p, p ∈ (iterG lf v kids j (val a, S)).2 -> Dom p.2) /\
      (Found.Pnp631.NZ a -> Found.Pnp631.NZ a')
  | 0, a, S, hS => ⟨a, rfl, rfl, hS, fun h => h⟩
  | j + 1, a, S, hS => by
    have ⟨a1, e1, v1, n1⟩ := step_code lf v kids cd lfB vB kB d0 Dom hl hv hk a S hS
    have hS1 := dom_step lf v kids Dom hD (val a) S hS
    have ⟨a2, e2, v2, d2, n2⟩ := iter_code j a1 (stepG lf v kids (val a) S).2 hS1
    refine ⟨a2, ?_, ?_, ?_, fun h => n2 (n1 h)⟩
    · show iterL (stepK lfB vB kB d0) j (stepK lfB vB kB d0 (stG cd a S)) = _
      rw [e1, e2, v1, iter_shift]
    · rw [v2, v1, iter_shift]
    · rw [← iter_shift]
      rw [v1] at d2
      exact d2

/-- From one entry, nd m x coded steps end on the empty stack with the tree value in binary. -/
theorem run_code (hne : forall x, lf x = false -> Exists fun y => Exists fun ys => kids x = y :: ys)
    (m : Nat) (x : α) (hx : Dom x) :
    Exists fun a' => iterL (stepK lfB vB kB d0) (nd lf kids m x) (stG cd [] [(m, x)]) = stG cd a' [] /\
      val a' = tv lf v kids m x := by
  have ⟨a', e, va, _, _⟩ := iter_code lf v kids cd lfB vB kB d0 Dom hl hv hk hD (nd lf kids m x) [] [(m, x)]
    (fun p hp => by
      cases hp with
      | head => exact hx
      | tail _ h => cases h)
  have r := (run_tree lf v kids hne m x).1
  have r' : iterG lf v kids (nd lf kids m x) (val [], [(m, x)]) = (tv lf v kids m x, []) := r
  rw [r'] at e va
  exact ⟨a', e, va⟩
end

end Found.Pnp649

#print axioms Found.Pnp649.mem_mapF
#print axioms Found.Pnp649.dom_app
#print axioms Found.Pnp649.dom_step
#print axioms Found.Pnp649.iter_shift
#print axioms Found.Pnp649.iter_code
#print axioms Found.Pnp649.run_code
