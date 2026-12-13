/-
  T330 piece 1470. found/Pnp1470 -- consistency of the decoded item list (route (a)-2, PNP_MAP note
  91 progress 105, (S)): an entry of wOf blk val n (Pnp1466) is (blk i, val i) for some i < n, so the
  list is consistent in the sense of Pnp1279 (Cons) as soon as every item i < n has its block off J,
  is covered, and carries the value F (blk i) of its read predecessors. jany_items: the J-scan
  conclusion of valsJ_run (no J entry equals an item's block number) puts every item block off jAny.

  mem_wOf, cons_wOf, jany_items.
    * mem_wOf, cons_wOf, jany_items.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1469

namespace Found.Pnp1470

open Found.Pnp774 (binV)
open Found.Pnp690 (look)
open Found.Pnp1279 (CovW Cons vw)
open Found.Pnp1446 (jE)
open Found.Pnp1466 (jAny wOf)
open Found.Pnp1467 (mem_app)
open Found.Pnp1469 (jany_false)

theorem mem_wOf {α : Type} (blk : Nat -> Nat) (val : Nat -> α) (e : Prod Nat α) :
    forall n, e ∈ wOf blk val n -> Exists fun i => i < n /\ e = (blk i, val i)
  | 0, h => nomatch h
  | n + 1, h => by
    cases mem_app e (wOf blk val n) _ h with
    | inl h1 =>
      obtain ⟨i, hi, ei⟩ := mem_wOf blk val e n h1
      exact ⟨i, Nat.lt_succ_of_lt hi, ei⟩
    | inr h2 =>
      cases h2 with
      | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
      | tail _ h3 => exact nomatch h3

theorem cons_wOf {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (blk : Nat -> Nat) (val : Nat -> α) (n : Nat)
    (hJ : forall i, i < n -> J (blk i) = false)
    (hC : forall i, i < n -> CovW pr J (wOf blk val n) (blk i))
    (hV : forall i, i < n -> val i = F (blk i) (look (vw d J g (wOf blk val n)) (pr (blk i)))) :
    Cons d pr F J g (wOf blk val n) := by
  intro e he
  obtain ⟨i, hi, ei⟩ := mem_wOf blk val e n he
  rw [ei]
  exact ⟨hJ i hi, hC i hi, hV i hi⟩

theorem jany_items (xs : List (List Bool)) (k P W nJ n : Nat) (blk : Nat -> Nat)
    (h : forall i, i < n -> forall e, e < nJ -> binV (jE xs k P W e) ≠ blk i) :
    forall i, i < n -> jAny xs k P W nJ (blk i) = false :=
  fun i hi => jany_false xs k P W nJ (blk i) (fun e he => h i hi e he)

end Found.Pnp1470

#print axioms Found.Pnp1470.mem_wOf
#print axioms Found.Pnp1470.cons_wOf
#print axioms Found.Pnp1470.jany_items
