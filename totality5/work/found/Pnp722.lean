/-
  T330 piece 722. found/Pnp722 -- where the input bits sit on the start tape of a register program
  (route (a)-3, step (a3-2): the input layer of the circuit is constants and input variables).

  The start tape startT R (inpR l) (Pnp58) lays the input l in register 13. Its bit at cell d + 1 on
  the value track trV R 13 is bit d of the reversed input (start_val). Every other bit depends only on
  the length of l (start_same): two inputs of the same length give the same bit. So the input layer
  of the circuit for inputs of length n has one input variable per value cell of register 13 and
  constants elsewhere.
    * has_len, inpR_len, blt_drop, start_val, start_same.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp719

namespace Found.Pnp722

open Found.Pnp7 (nthd)
open Found.Pnp20 (selR)
open Found.Pnp52 (rv rv_len)
open Found.Pnp56 (trV)
open Found.Pnp58 (has stB dropR dropR_add blt_add)
open Found.Pnp59 (inpR inpR_13 inpR_other)

theorem has_len : forall (L L' : List Bool) (d : Nat), L.length = L'.length -> has L d = has L' d
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: L, _ :: L', d + 1, h => has_len L L' d (Nat.succ.inj h)

theorem inpR_len (l l' : List Bool) (hl : l.length = l'.length) (i : Nat) : (inpR l i).length = (inpR l' i).length := by
  show (selR (Nat.beq i 13) l []).length = (selR (Nat.beq i 13) l' []).length
  cases Nat.beq i 13 with
  | true => exact hl
  | false => rfl

/-- If m is not below R, then m = dropR m R + R. -/
theorem blt_drop : forall (m R : Nat), Nat.blt m R = false -> m = dropR m R + R
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | m + 1, R + 1, h => congrArg Nat.succ (blt_drop m R h)

/-- The value track of register 13 holds the reversed input. -/
theorem start_val (R : Nat) (l : List Bool) (d : Nat) : stB R (inpR l) (d + 1) (13 + R + 2) = nthd (rv l) d := by
  show Found.Pnp12.sel (Nat.blt (13 + R) R) _ (nthd (rv (inpR l (dropR (13 + R) R))) d) = nthd (rv l) d
  rw [blt_add, dropR_add, inpR_13]
  rfl

/-- Every other start bit depends only on the length of the input. -/
theorem start_same (R : Nat) (l l' : List Bool) (hl : l.length = l'.length) (j i : Nat)
    (hi : Not (i = 13 + R + 2)) : stB R (inpR l) j i = stB R (inpR l') j i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ m =>
      cases j with
      | zero => rfl
      | succ d =>
        show Found.Pnp12.sel (Nat.blt m R) (has (rv (inpR l m)) d) (nthd (rv (inpR l (dropR m R))) d) =
          Found.Pnp12.sel (Nat.blt m R) (has (rv (inpR l' m)) d) (nthd (rv (inpR l' (dropR m R))) d)
        cases eb : Nat.blt m R with
        | true =>
          show has (rv (inpR l m)) d = has (rv (inpR l' m)) d
          exact has_len _ _ d (by rw [rv_len, rv_len]; exact inpR_len l l' hl m)
        | false =>
          show nthd (rv (inpR l (dropR m R))) d = nthd (rv (inpR l' (dropR m R))) d
          cases e13 : Nat.beq (dropR m R) 13 with
          | false => rw [inpR_other l _ e13, inpR_other l' _ e13]
          | true =>
            have e := Nat.eq_of_beq_eq_true e13
            have em := blt_drop m R eb
            rw [e] at em
            exact absurd (congrArg (fun z => z + 2) em) hi

end Found.Pnp722

#print axioms Found.Pnp722.has_len
#print axioms Found.Pnp722.inpR_len
#print axioms Found.Pnp722.blt_drop
#print axioms Found.Pnp722.start_val
#print axioms Found.Pnp722.start_same
