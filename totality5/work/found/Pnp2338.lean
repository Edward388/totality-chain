/-
  T330 piece 2338. found/Pnp2338 -- a run record as a bit string (cell 3, step (S0'): the witness of the replay
  verifier).

  rcode writes a record entry none as the bit false and some b as true followed by b; rdec reads such a string back,
  one entry at a time with fuel equal to the string length (structural recursion). rdec_rcode: the record is read back
  exactly; len_rcode_le: the string has at most two bits per entry, and at least one (le_len_rcode). So a record of a
  run of length T is a witness of length between T and 2 T.
    * rcode, ent, rcode, rdec, rdec_ent, len_ent, rdec_nil, rdec_rcode, len_rcode_le, le_len_rcode, rdec_self.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp650
import lib.Semi

namespace Found.Pnp2338

set_option autoImplicit false

open Found.Pnp650 (len_app)

def ent : Option Bool -> List Bool
  | none => [false]
  | some b => [true, b]

def rcode : List (Option Bool) -> List Bool
  | [] => []
  | o :: t => ent o ++ rcode t

/-- Read entries with fuel. -/
def rdec : Nat -> List Bool -> List (Option Bool)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, false :: l => none :: rdec k l
  | _ + 1, [true] => []
  | k + 1, true :: b :: l => some b :: rdec k l

theorem rdec_ent (k : Nat) (o : Option Bool) (l : List Bool) : rdec (k + 1) (ent o ++ l) = o :: rdec k l := by
  cases o with
  | none => rfl
  | some b => rfl

theorem len_ent (o : Option Bool) : 1 <= (ent o).length /\ (ent o).length <= 2 := by
  cases o with
  | none => exact And.intro (Nat.le_refl 1) (Nat.le_succ 1)
  | some _ => exact And.intro (Nat.le_succ 1) (Nat.le_refl 2)

theorem rdec_nil : forall k : Nat, rdec k [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem rdec_rcode : forall (t : List (Option Bool)) (k : Nat), t.length <= k -> rdec k (rcode t) = t
  | [], k, _ => rdec_nil k
  | o :: t, 0, h => absurd h (Nat.not_succ_le_zero _)
  | o :: t, k + 1, h => by
    show rdec (k + 1) (ent o ++ rcode t) = o :: t
    rw [rdec_ent, rdec_rcode t k (Nat.le_of_succ_le_succ h)]

theorem len_rcode_le : forall t : List (Option Bool), (rcode t).length <= t.length + t.length
  | [] => Nat.le_refl 0
  | o :: t => by
    show (ent o ++ rcode t).length <= (t.length + 1) + (t.length + 1)
    rw [len_app]
    have e : (t.length + 1) + (t.length + 1) = 2 + (t.length + t.length) := by lib_nat
    rw [e]
    exact Nat.add_le_add (len_ent o).2 (len_rcode_le t)

theorem le_len_rcode : forall t : List (Option Bool), t.length <= (rcode t).length
  | [] => Nat.le_refl 0
  | o :: t => by
    show t.length + 1 <= (ent o ++ rcode t).length
    rw [len_app, Nat.add_comm]
    exact Nat.add_le_add (len_ent o).1 (le_len_rcode t)

/-- Decoding with the string length as fuel. -/
theorem rdec_self (t : List (Option Bool)) : rdec (rcode t).length (rcode t) = t :=
  rdec_rcode t _ (le_len_rcode t)

end Found.Pnp2338
#print axioms Found.Pnp2338.ent
#print axioms Found.Pnp2338.rcode
#print axioms Found.Pnp2338.rdec
#print axioms Found.Pnp2338.rdec_ent
#print axioms Found.Pnp2338.len_ent
#print axioms Found.Pnp2338.rdec_nil
#print axioms Found.Pnp2338.rdec_rcode
#print axioms Found.Pnp2338.len_rcode_le
#print axioms Found.Pnp2338.le_len_rcode
#print axioms Found.Pnp2338.rdec_self
