/-
  T330 piece 857. found/Pnp857 -- a binary decrement circuit and a zero test (route (a)-3: the
  left neighbour leftIdx W j of a tableau cell is j - 1, or W when j = 0, so the address part of a
  violation circuit needs decrement and a zero test).

  allOff x n says the bits x 0, ..., x (n - 1) are all 0; decB x i = x i xor (all lower bits are 0).
  Then valB (decB x) n + 1 = valB x n + 2^n [all n bits are 0] (dec_val): decB subtracts one, with
  the borrow out of the top bit. As formulas, zeroF n computes allOff x n (ev_zeroF) with
  n gates (gates_zeroF), and decF i computes decB x i (ev_decF).
    * allOff, decB, zeroF, decF; dec_val, ev_zeroF, ev_decF, gates_zeroF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp854

namespace Found.Pnp857

open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (rdV)
open Found.Pnp854 (valB xb xorF ev_xorF)

def allOff (x : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | n + 1 => allOff x n && !x n

def decB (x : Nat -> Bool) (i : Nat) : Bool := xb (allOff x i) (x i)

theorem dec_val (x : Nat -> Bool) : forall n : Nat, valB (decB x) n + 1 = valB x n + pow2 n * bv (allOff x n)
  | 0 => rfl
  | n + 1 => by
    have ih := dec_val x n
    show valB (decB x) n + pow2 n * bv (xb (allOff x n) (x n)) + 1 =
      valB x n + pow2 n * bv (x n) + (pow2 n + pow2 n) * bv (allOff x n && !x n)
    cases ha : allOff x n with
    | false =>
      rw [ha] at ih
      have e : valB (decB x) n + 1 = valB x n := by rw [ih]; exact Nat.add_zero _
      cases x n with
      | false =>
        show valB (decB x) n + pow2 n * 0 + 1 = valB x n + pow2 n * 0 + (pow2 n + pow2 n) * 0
        rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.add_zero]
        exact e
      | true =>
        show valB (decB x) n + pow2 n * 1 + 1 = valB x n + pow2 n * 1 + (pow2 n + pow2 n) * 0
        rw [Nat.mul_zero, Nat.add_zero, Nat.add_right_comm, e]
        rfl
    | true =>
      rw [ha] at ih
      have e : valB (decB x) n + 1 = valB x n + pow2 n := by rw [ih]; exact congrArg (fun z => valB x n + z) (Nat.mul_one _)
      cases x n with
      | false =>
        show valB (decB x) n + pow2 n * 1 + 1 = valB x n + pow2 n * 0 + (pow2 n + pow2 n) * 1
        rw [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mul_one, Nat.add_right_comm, e, Nat.add_assoc]
        rfl
      | true =>
        show valB (decB x) n + pow2 n * 0 + 1 = valB x n + pow2 n * 1 + (pow2 n + pow2 n) * 0
        rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero, Nat.mul_one]
        exact e

/-- The conjunction of the negated inputs 0, ..., n - 1. -/
def zeroF : Nat -> FmV (Sum Nat Nat)
  | 0 => .cst true
  | n + 1 => .and (zeroF n) (.neg (.var (.inl n)))

def decF (i : Nat) : FmV (Sum Nat Nat) := xorF (zeroF i) (.var (.inl i))

theorem ev_zeroF (x : Nat -> Bool) (vs : List Bool) : forall n, evV (rdV x vs) (zeroF n) = allOff x n
  | 0 => rfl
  | n + 1 => by
    show (evV (rdV x vs) (zeroF n) && !x n) = (allOff x n && !x n)
    rw [ev_zeroF x vs n]

theorem ev_decF (x : Nat -> Bool) (vs : List Bool) (i : Nat) : evV (rdV x vs) (decF i) = decB x i := by
  show evV (rdV x vs) (xorF (zeroF i) (.var (.inl i))) = xb (allOff x i) (x i)
  rw [ev_xorF, ev_zeroF]
  rfl

theorem gates_zeroF : forall n, gatesV (zeroF n) = n
  | 0 => rfl
  | n + 1 => by
    show gatesV (zeroF n) + 0 + 1 = n + 1
    rw [gates_zeroF n]

end Found.Pnp857

#print axioms Found.Pnp857.dec_val
#print axioms Found.Pnp857.ev_zeroF
#print axioms Found.Pnp857.ev_decF
#print axioms Found.Pnp857.gates_zeroF
