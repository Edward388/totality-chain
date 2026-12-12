/-
  T330 piece 354. found/Pnp354 -- positions read back variables of the term (route W, algorithmic
  side: seventeenth piece toward satisfiability of bounded-depth circuits; the decoder reads a
  block's variables from positions, and they are variables of the term).

  Every variable read by pick t S is a variable of t (pick_mem), and pick t S has at most |S|
  entries (pick_len).
    * nthV_vs, pick_mem, pick_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp353

namespace Found.Pnp354

open Found.Pnp337 (Term)
open Found.Pnp339 (vs)
open Found.Pnp353 (nthV pick)
open Found.Pnp115 (mem_cons_cases)

theorem nthV_vs : forall (t : Term) (i v : Nat), nthV t i = some v -> v ∈ vs t
  | [], _, _, h => nomatch h
  | l :: _, 0, v, h => by
    have e : l.2 = v := Option.some.inj h
    rw [← e]; exact List.Mem.head _
  | _ :: t, i + 1, v, h => List.Mem.tail _ (nthV_vs t i v h)

theorem pick_mem (t : Term) : forall (S : List Nat) (v : Nat), v ∈ pick t S -> v ∈ vs t
  | [], _, h => nomatch h
  | i :: S, v, h => by
    revert h
    show v ∈ (match nthV t i with
      | some w => w :: pick t S
      | none => pick t S) -> v ∈ vs t
    cases e : nthV t i with
    | some w =>
      intro h
      cases mem_cons_cases h with
      | inl ev => rw [ev]; exact nthV_vs t i w e
      | inr h' => exact pick_mem t S v h'
    | none => intro h; exact pick_mem t S v h

theorem pick_len (t : Term) : forall S : List Nat, (pick t S).length <= S.length
  | [] => Nat.le_refl 0
  | i :: S => by
    show (match nthV t i with
      | some w => w :: pick t S
      | none => pick t S).length <= S.length + 1
    cases nthV t i with
    | some w => exact Nat.succ_le_succ (pick_len t S)
    | none => exact Nat.le_succ_of_le (pick_len t S)

end Found.Pnp354

#print axioms Found.Pnp354.nthV_vs
#print axioms Found.Pnp354.pick_mem
#print axioms Found.Pnp354.pick_len
