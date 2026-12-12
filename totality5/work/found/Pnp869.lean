/-
  T330 piece 869. found/Pnp869 -- comparing two blocks of inputs (route (a)-3: the table circuit is
  asked for the cell at an address, and the check circuit must know when two computed addresses are
  the same; this is the equality test of two n-bit blocks).

  eqv a b is true when the bits agree; agB x o1 o2 n is true when the blocks of x at o1 and at o2
  agree on their first n bits. The formula eqBF o1 o2 n computes it (ev_eqBF) with 4 n gates
  (gates_eqBF). agB is true exactly when every pair of bits below n agrees (agB_true, agB_of).
    * eqv, agB, eqvF, eqBF; eqv_xb, ev_eqvF, ev_eqBF, gates_eqBF, eqv_true, eqv_refl, and_l, and_r, agB_true, agB_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp860

namespace Found.Pnp869

open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (rdV)
open Found.Pnp854 (xb xorF ev_xorF)

def eqv : Bool -> Bool -> Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def agB (x : Nat -> Bool) (o1 o2 : Nat) : Nat -> Bool
  | 0 => true
  | n + 1 => agB x o1 o2 n && eqv (x (o1 + n)) (x (o2 + n))

/-- Agreement of two inputs: not xor. -/
def eqvF (a b : FmV (Sum Nat Nat)) : FmV (Sum Nat Nat) := .neg (xorF a b)

def eqBF (o1 o2 : Nat) : Nat -> FmV (Sum Nat Nat)
  | 0 => .cst true
  | n + 1 => .and (eqBF o1 o2 n) (eqvF (.var (.inl (o1 + n))) (.var (.inl (o2 + n))))

theorem eqv_xb : forall a b : Bool, (!xb a b) = eqv a b
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem ev_eqvF (a : Sum Nat Nat -> Bool) (f g : FmV (Sum Nat Nat)) : evV a (eqvF f g) = eqv (evV a f) (evV a g) := by
  show (!evV a (xorF f g)) = _
  rw [ev_xorF, eqv_xb]

theorem ev_eqBF (x : Nat -> Bool) (vs : List Bool) (o1 o2 : Nat) :
    forall n, evV (rdV x vs) (eqBF o1 o2 n) = agB x o1 o2 n
  | 0 => rfl
  | n + 1 => by
    show (evV (rdV x vs) (eqBF o1 o2 n) && evV (rdV x vs) (eqvF (.var (.inl (o1 + n))) (.var (.inl (o2 + n))))) = _
    rw [ev_eqBF x vs o1 o2 n, ev_eqvF]
    rfl

theorem gates_eqBF (o1 o2 : Nat) : forall n, gatesV (eqBF o1 o2 n) = 4 * n
  | 0 => rfl
  | n + 1 => by
    have e : gatesV (eqBF o1 o2 (n + 1)) = gatesV (eqBF o1 o2 n) + 3 + 1 := rfl
    rw [e, gates_eqBF o1 o2 n]
    lib_nat

theorem eqv_true : forall a b : Bool, eqv a b = true -> a = b
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem eqv_refl : forall a : Bool, eqv a a = true
  | false => rfl
  | true => rfl

theorem and_l : forall a b : Bool, (a && b) = true -> a = true
  | true, _, _ => rfl
  | false, _, h => Bool.noConfusion h

theorem and_r : forall a b : Bool, (a && b) = true -> b = true
  | _, true, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, false, h => Bool.noConfusion h

theorem agB_true (x : Nat -> Bool) (o1 o2 : Nat) :
    forall n, agB x o1 o2 n = true -> forall i, i < n -> x (o1 + i) = x (o2 + i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h1 := and_l _ _ h
    have h2 := and_r _ _ h
    cases Nat.lt_or_ge i n with
    | inl lt => exact agB_true x o1 o2 n h1 i lt
    | inr ge =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      rw [e]
      exact eqv_true _ _ h2

theorem agB_of (x : Nat -> Bool) (o1 o2 : Nat) :
    forall n, (forall i, i < n -> x (o1 + i) = x (o2 + i)) -> agB x o1 o2 n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (agB x o1 o2 n && eqv (x (o1 + n)) (x (o2 + n))) = true
    rw [agB_of x o1 o2 n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), eqv_refl]
    rfl

end Found.Pnp869

#print axioms Found.Pnp869.eqv_xb
#print axioms Found.Pnp869.ev_eqvF
#print axioms Found.Pnp869.ev_eqBF
#print axioms Found.Pnp869.gates_eqBF
#print axioms Found.Pnp869.eqv_true
#print axioms Found.Pnp869.eqv_refl
#print axioms Found.Pnp869.and_l
#print axioms Found.Pnp869.and_r
#print axioms Found.Pnp869.agB_true
#print axioms Found.Pnp869.agB_of
