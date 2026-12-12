/-
  T330 piece 742. found/Pnp742 -- the output formula on the layout wires (route (a)-3, step (a3-2)).

  Track i + 1 of cell j is bit M.m + i + 2 of the layout of cell j (lay_track). topF ix A V p n is
  the formula, over the wires ix j bit, that ORs (track A at j) and not (track A at j + 1) and
  (track V at j) for j = p, ..., p + n - 1; if the wires carry the layout bits of a tape, its value
  is topBit of that tape (topF_val, Pnp739), so one extra wire reads the output of the circuit.
  Its size is 3 gates per cell (gates_topF).
    * topF; lay_track, topF_val, gates_topF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp739
import found.Pnp314
import found.Pnp44

namespace Found.Pnp742

open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp43 (TMk Tape pick_hi)
open Found.Pnp44 (TCk lay)
open Found.Pnp739 (topBit)

/-- Track i + 1 of a cell is a layout bit. -/
theorem lay_track (M : TMk) (c : TCk) (j i : Nat) : lay M c j (M.m + i + 2) = c.tape j (i + 1) :=
  pick_hi M.m i _ _

def topF (ix : Nat -> Nat -> Nat) (bA bV : Nat) : Nat -> Nat -> FmV (Sum Nat Nat)
  | _, 0 => .cst false
  | p, n + 1 => .or (.and (.and (.var (.inr (ix p bA))) (.neg (.var (.inr (ix (p + 1) bA))))) (.var (.inr (ix p bV))))
      (topF ix bA bV (p + 1) n)

theorem topF_val (a : Sum Nat Nat -> Bool) (t : Tape) (ix : Nat -> Nat -> Nat) (bA bV A V : Nat)
    (hA : forall j, a (.inr (ix j bA)) = t j A) (hV : forall j, a (.inr (ix j bV)) = t j V) :
    forall p n, evV a (topF ix bA bV p n) = topBit t A V p n
  | _, 0 => rfl
  | p, n + 1 => by
    show ((a (.inr (ix p bA)) && !(a (.inr (ix (p + 1) bA))) && a (.inr (ix p bV))) ||
      evV a (topF ix bA bV (p + 1) n)) = ((t p A && !(t (p + 1) A) && t p V) || topBit t A V (p + 1) n)
    rw [hA p, hA (p + 1), hV p, topF_val a t ix bA bV A V hA hV (p + 1) n]

theorem gates_topF (ix : Nat -> Nat -> Nat) (bA bV : Nat) : forall p n, gatesV (topF ix bA bV p n) <= 3 * n
  | _, 0 => Nat.le_refl 0
  | p, n + 1 => by
    have ih := gates_topF ix bA bV (p + 1) n
    show 0 + 0 + 1 + 0 + 1 + gatesV (topF ix bA bV (p + 1) n) + 1 <= 3 * n + 3
    rw [show 0 + 0 + 1 + 0 + 1 = 2 from rfl, Nat.add_comm 2]
    exact Nat.add_le_add_right ih 3

end Found.Pnp742

#print axioms Found.Pnp742.lay_track
#print axioms Found.Pnp742.topF_val
#print axioms Found.Pnp742.gates_topF
