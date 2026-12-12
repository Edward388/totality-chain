/-
  T330 piece 692. found/Pnp692 -- the last earlier block with a property (route (a)-2, step (iii):
  the predecessors of a block in the PPST block graph are the last earlier blocks that touched the
  segments it reads).

  lastB p j is the largest i < j with p i, if there is one. It is below j and has the property
  (lastB_some); every block strictly between it and j lacks the property (lastB_gap); and if there
  is none, no block below j has it (lastB_none). With Pnp674.seg_from: a block reads its segment from
  the output of lastB (touches segment) j, so the block graph has the edges lastB ... j -> j.
    * lastB; lastB_some, lastB_gap, lastB_none.
  Written with ASCII forms only. CIC dependence: none.
-/
namespace Found.Pnp692

/-- The largest i < j with p i. -/
def lastB (p : Nat -> Bool) : Nat -> Option Nat
  | 0 => none
  | j + 1 => match p j with
    | true => some j
    | false => lastB p j

theorem lastB_some (p : Nat -> Bool) : forall j w, lastB p j = some w -> w < j /\ p w = true
  | 0, _, h => nomatch h
  | j + 1, w, h => by
    revert h
    show (match p j with
      | true => some j
      | false => lastB p j) = some w -> w < j + 1 /\ p w = true
    cases e : p j with
    | true =>
      intro h
      have q : j = w := Option.some.inj h
      rw [<- q]
      exact ⟨Nat.lt_succ_self j, e⟩
    | false =>
      intro h
      have r := lastB_some p j w h
      exact ⟨Nat.lt_succ_of_lt r.1, r.2⟩

theorem lastB_gap (p : Nat -> Bool) : forall j w, lastB p j = some w -> forall i, w < i -> i < j -> p i = false
  | 0, _, h, _, _, _ => nomatch h
  | j + 1, w, h, i, hwi, hij => by
    revert h
    show (match p j with
      | true => some j
      | false => lastB p j) = some w -> p i = false
    cases e : p j with
    | true =>
      intro h
      have q : j = w := Option.some.inj h
      rw [<- q] at hwi
      exact absurd (Nat.lt_of_lt_of_le hwi (Nat.le_of_lt_succ hij)) (Nat.lt_irrefl j)
    | false =>
      intro h
      cases Nat.lt_or_ge i j with
      | inl hl => exact lastB_gap p j w h i hwi hl
      | inr hl =>
        have q : i = j := Nat.le_antisymm (Nat.le_of_lt_succ hij) hl
        rw [q]; exact e

theorem lastB_none (p : Nat -> Bool) : forall j, lastB p j = none -> forall i, i < j -> p i = false
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | j + 1, h, i, hi => by
    revert h
    show (match p j with
      | true => some j
      | false => lastB p j) = none -> p i = false
    cases e : p j with
    | true => exact fun h => nomatch h
    | false =>
      intro h
      cases Nat.lt_or_ge i j with
      | inl hl => exact lastB_none p j h i hl
      | inr hl =>
        have q : i = j := Nat.le_antisymm (Nat.le_of_lt_succ hi) hl
        rw [q]; exact e

end Found.Pnp692

#print axioms Found.Pnp692.lastB_some
#print axioms Found.Pnp692.lastB_gap
#print axioms Found.Pnp692.lastB_none
