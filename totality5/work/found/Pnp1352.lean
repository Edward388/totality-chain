/-
  T330 piece 1352. found/Pnp1352 -- the zero slot (route (a)-2, step (viii), PNP_MAP note 91
  progress 49): a register whose cells no earlier block touched (lastB = none) reads its cells from
  node 0 of the value table, whose slots are all 0 bits. zB W is W false bits. rdL_zero: reading W
  bits that are all 0 gives zB W in front of the accumulator; valid_zero and dec_zero: an even run of
  0 bits is a valid code and decodes to none cells only; load_zero: loading from it is loading from
  the empty list (Pnp1348.dec_pad), so the zero slot stands for the empty cell list).

  zB; zB_cons, rdL_zero, valid_zero, dec_zero, load_zero.
    * zB; rdL_zero, valid_zero, dec_zero, load_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1348
import found.Pnp1338

namespace Found.Pnp1352

open Found.Pnp1289 (rb rdL)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1338 (validB decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1348 (dec_pad)

/-- W false bits. -/
def zB : Nat -> List Bool
  | 0 => []
  | k + 1 => false :: zB k

theorem zB_cons : forall (W : Nat) (acc : List Bool), zB W ++ (false :: acc) = false :: (zB W ++ acc)
  | 0, _ => rfl
  | W + 1, acc => congrArg (List.cons false) (zB_cons W acc)

/-- Reading bits that are all 0. -/
theorem rdL_zero (xs : List (List Bool)) (k : Nat) :
    forall (W pos : Nat) (acc : List Bool), (forall i, i < W -> rb xs k (pos + i) = false) ->
      rdL xs k pos W acc = zB W ++ acc
  | 0, _, _, _ => rfl
  | W + 1, pos, acc, h => by
    have h0 : rb xs k pos = false := h 0 (Nat.zero_lt_succ W)
    have h1 : forall i, i < W -> rb xs k (pos + 1 + i) = false := fun i hi => by
      have e : pos + 1 + i = pos + (i + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 i]
      rw [e]; exact h (i + 1) (Nat.succ_lt_succ hi)
    show rdL xs k (pos + 1) W (rb xs k pos :: acc) = false :: zB W ++ acc
    rw [h0, rdL_zero xs k W (pos + 1) (false :: acc) h1]
    exact zB_cons W acc

theorem valid_zero : forall h : Nat, validB (zB (2 * h)) = true
  | 0 => rfl
  | h + 1 => by show validB (false :: false :: zB (2 * h)) = true; exact valid_zero h

theorem dec_zero : forall h : Nat, decC (zB (2 * h)) = nN h
  | 0 => rfl
  | h + 1 => by show none :: decC (zB (2 * h)) = none :: nN h; rw [dec_zero h]

/-- Loading from the zero slot is loading from the empty list. -/
theorem load_zero (n k h : Nat) : decL n (dropC k (decC (zB (2 * h)))) = decL n (dropC k []) := by
  rw [dec_zero h]
  exact dec_pad n k [] h

end Found.Pnp1352

#print axioms Found.Pnp1352.zB_cons
#print axioms Found.Pnp1352.rdL_zero
#print axioms Found.Pnp1352.valid_zero
#print axioms Found.Pnp1352.dec_zero
#print axioms Found.Pnp1352.load_zero
