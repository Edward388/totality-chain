/-
  T330 piece 854. found/Pnp854 -- a binary increment circuit (route (a)-3: the address part of a
  violation circuit computes the neighbours (t + 1, j) and (t, j + 1) of a tableau index, so it
  needs increment on binary numbers).

  valB x n is the value of the bits x 0, ..., x (n - 1) (least significant first); allOn x n says
  they are all 1; incB x i = x i xor (all lower bits are 1). Then
  valB (incB x) n + 2^n [all n bits are 1] = valB x n + 1 (inc_val): incB adds one, with the carry
  out of the top bit. As formulas over the inputs, incF i computes incB x i (ev_incF) with
  2 i + 3 gates (gates_incF).
    * valB, allOn, xb, incB, andAllF, xorF, incF; inc_val, ev_andAll, ev_xorF, ev_incF, gates_andAll, gates_incF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp679
import found.Owf2
import lib.Semi

namespace Found.Pnp854

open Found.Pnp9 (pow2)
open Found.Owf2 (bv)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (rdV)

def valB (x : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => valB x n + pow2 n * bv (x n)

def allOn (x : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | n + 1 => allOn x n && x n

def xb : Bool -> Bool -> Bool
  | false, b => b
  | true, b => !b

def incB (x : Nat -> Bool) (i : Nat) : Bool := xb (allOn x i) (x i)

theorem inc_val (x : Nat -> Bool) : forall n : Nat, valB (incB x) n + pow2 n * bv (allOn x n) = valB x n + 1
  | 0 => rfl
  | n + 1 => by
    have ih := inc_val x n
    show valB (incB x) n + pow2 n * bv (xb (allOn x n) (x n)) + (pow2 n + pow2 n) * bv (allOn x n && x n) =
      valB x n + pow2 n * bv (x n) + 1
    cases ha : allOn x n with
    | false =>
      rw [ha] at ih
      cases x n with
      | false =>
        show valB (incB x) n + pow2 n * 0 + (pow2 n + pow2 n) * 0 = valB x n + pow2 n * 0 + 1
        have e : valB (incB x) n + pow2 n * 0 = valB x n + 1 := ih
        rw [e, Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
      | true =>
        show valB (incB x) n + pow2 n * 1 + (pow2 n + pow2 n) * 0 = valB x n + pow2 n * 1 + 1
        have e : valB (incB x) n + pow2 n * 0 = valB x n + 1 := ih
        rw [Nat.mul_zero, Nat.add_zero] at e
        rw [e, Nat.mul_zero, Nat.add_zero]
        lib_nat
    | true =>
      rw [ha] at ih
      cases x n with
      | false =>
        show valB (incB x) n + pow2 n * 1 + (pow2 n + pow2 n) * 0 = valB x n + pow2 n * 0 + 1
        rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]
        exact ih
      | true =>
        show valB (incB x) n + pow2 n * 0 + (pow2 n + pow2 n) * 1 = valB x n + pow2 n * 1 + 1
        have e : valB (incB x) n + pow2 n * 1 = valB x n + 1 := ih
        have e2 : valB (incB x) n + pow2 n * 0 + (pow2 n + pow2 n) * 1 = valB (incB x) n + pow2 n * 1 + pow2 n := by lib_nat
        rw [e2, e]
        lib_nat

/-- The conjunction of inputs 0, ..., i - 1. -/
def andAllF : Nat -> FmV (Sum Nat Nat)
  | 0 => .cst true
  | i + 1 => .and (andAllF i) (.var (.inl i))

def xorF (a b : FmV (Sum Nat Nat)) : FmV (Sum Nat Nat) := .or (.and a (.neg b)) (.and (.neg a) b)

def incF (i : Nat) : FmV (Sum Nat Nat) := xorF (andAllF i) (.var (.inl i))

theorem ev_andAll (x : Nat -> Bool) (vs : List Bool) : forall i, evV (rdV x vs) (andAllF i) = allOn x i
  | 0 => rfl
  | i + 1 => by
    show (evV (rdV x vs) (andAllF i) && x i) = (allOn x i && x i)
    rw [ev_andAll x vs i]

theorem ev_xorF (a : Sum Nat Nat -> Bool) (f g : FmV (Sum Nat Nat)) : evV a (xorF f g) = xb (evV a f) (evV a g) := by
  show ((evV a f && !evV a g) || (!evV a f && evV a g)) = xb (evV a f) (evV a g)
  cases evV a f <;> cases evV a g <;> rfl

theorem ev_incF (x : Nat -> Bool) (vs : List Bool) (i : Nat) : evV (rdV x vs) (incF i) = incB x i := by
  show evV (rdV x vs) (xorF (andAllF i) (.var (.inl i))) = xb (allOn x i) (x i)
  rw [ev_xorF, ev_andAll]
  rfl

theorem gates_andAll : forall i, gatesV (andAllF i) = i
  | 0 => rfl
  | i + 1 => by
    show gatesV (andAllF i) + 0 + 1 = i + 1
    rw [gates_andAll i]

theorem gates_incF (i : Nat) : gatesV (incF i) = i + i + 3 := by
  show gatesV (andAllF i) + 0 + 1 + (gatesV (andAllF i) + 0 + 1) + 1 = i + i + 3
  rw [gates_andAll]
  lib_nat

end Found.Pnp854

#print axioms Found.Pnp854.inc_val
#print axioms Found.Pnp854.ev_andAll
#print axioms Found.Pnp854.ev_xorF
#print axioms Found.Pnp854.ev_incF
#print axioms Found.Pnp854.gates_andAll
#print axioms Found.Pnp854.gates_incF
