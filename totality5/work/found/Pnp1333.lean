/-
  T330 piece 1333. found/Pnp1333 -- a chain of blocks with an invariant (route (a)-2, step (viii),
  PNP_MAP note 91 progress 45, parts (c5) and (c7): the checker loads each simulated register r < T
  in turn, and later checks the readout of each register in turn, by straight-line code: block r runs
  from o r to o (r + 1). chain_blocks: if every block r < K takes a state satisfying the invariant
  P r to one satisfying P (r + 1) within cost r steps, then the whole chain takes P 0 to P K within
  sumN cost K steps. chain_exit: the same for checks that may also leave to a rejecting exit Nn; then
  the run ends at o K with P K, or at Nn).

  sumN, chain_blocks, chain_exit.
    * sumN; chain_blocks, chain_exit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1332

namespace Found.Pnp1333

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)

/-- cost 0 + ... + cost (K - 1). -/
def sumN (cost : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | K + 1 => sumN cost K + cost K

/-- A chain of blocks with an invariant. -/
theorem chain_blocks (xs : List (List Bool)) (q : List IIns) (o : Nat -> Nat) (P : Nat -> (Nat -> List Bool) -> Prop)
    (cost : Nat -> Nat)
    (step : forall r x, P r x -> Exists fun N => Exists fun y => N <= cost r /\ IRuns xs q N (o r) x (o (r + 1)) y /\ P (r + 1) y) :
    forall (K : Nat) (x : Nat -> List Bool), P 0 x ->
      Exists fun N => Exists fun y => N <= sumN cost K /\ IRuns xs q N (o 0) x (o K) y /\ P K y
  | 0, x, h => ⟨0, x, Nat.le_refl 0, ⟨rfl, fun _ => rfl⟩, h⟩
  | K + 1, x, h => by
    obtain ⟨N1, y1, b1, R1, p1⟩ := chain_blocks xs q o P cost step K x h
    obtain ⟨N2, y2, b2, R2, p2⟩ := step K y1 p1
    exact ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, p2⟩

/-- A chain of checks: each block either passes to the next or leaves to Nn. -/
theorem chain_exit (xs : List (List Bool)) (q : List IIns) (o : Nat -> Nat) (Nn : Nat)
    (P : Nat -> (Nat -> List Bool) -> Prop) (cost : Nat -> Nat)
    (step : forall r x, P r x -> Exists fun N => Exists fun y => N <= cost r /\
      ((IRuns xs q N (o r) x (o (r + 1)) y /\ P (r + 1) y) \/ IRuns xs q N (o r) x Nn y)) :
    forall (K : Nat) (x : Nat -> List Bool), P 0 x ->
      Exists fun N => Exists fun y => N <= sumN cost K /\
        ((IRuns xs q N (o 0) x (o K) y /\ P K y) \/ IRuns xs q N (o 0) x Nn y)
  | 0, x, h => ⟨0, x, Nat.le_refl 0, Or.inl ⟨⟨rfl, fun _ => rfl⟩, h⟩⟩
  | K + 1, x, h => by
    obtain ⟨N1, y1, b1, r1⟩ := chain_exit xs q o Nn P cost step K x h
    cases r1 with
    | inr R1 => exact ⟨N1, y1, Nat.le_trans b1 (Nat.le_add_right _ _), Or.inr R1⟩
    | inl c1 =>
      obtain ⟨R1, p1⟩ := c1
      obtain ⟨N2, y2, b2, r2⟩ := step K y1 p1
      refine ⟨N1 + N2, y2, Nat.add_le_add b1 b2, ?_⟩
      cases r2 with
      | inl c2 => exact Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 c2.1, c2.2⟩
      | inr R2 => exact Or.inr (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2)

end Found.Pnp1333

#print axioms Found.Pnp1333.chain_blocks
#print axioms Found.Pnp1333.chain_exit
