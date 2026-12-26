/-
  T330 piece 2873. found/Pnp2873 -- cell 3, step C2b-3b: the value of the adder's output.
  With val the value of a word, least significant bit first, and cOut the carry out of addBits, for words of the same
  length w: val (addBits c a b) + 2^w cOut = val a + val b + bv c (add_val). So the adder of Pnp2872 computes the sum
  modulo 2^w, and exactly when the sum is below 2^w (add_exact).
    * bv, val, cOut, add_val, add_exact.
  CIC dependence: none.
-/
import found.Pnp2872
import lib.Semi
namespace Found.Pnp2873
set_option autoImplicit false
open Found.Pnp2872 (addBits)

def bv (b : Bool) : Nat := match b with | false => 0 | true => 1

def val : List Bool -> Nat
  | [] => 0
  | b :: l => bv b + 2 * val l

/-- The carry out of addBits. -/
def cOut : Bool -> List Bool -> List Bool -> Bool
  | c, [], _ => c
  | c, a :: as, [] => cOut (c && a) as []
  | c, a :: as, b :: bs => cOut ((a && b) || (c && xor a b)) as bs

theorem bit_eq (c a b : Bool) :
    bv (xor c (xor a b)) + 2 * bv ((a && b) || (c && xor a b)) = bv a + bv b + bv c := by
  cases c <;> cases a <;> cases b <;> rfl

theorem pow_succ2 (w : Nat) : 2 ^ (w + 1) = 2 * 2 ^ w := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-- **Value of the adder's output.** -/
theorem add_val : forall (as bs : List Bool) (c : Bool), as.length = bs.length ->
    val (addBits c as bs) + 2 ^ as.length * bv (cOut c as bs) = val as + val bs + bv c
  | [], [], c, _ => by
    show 0 + 1 * bv c = 0 + 0 + bv c
    rw [Nat.one_mul]
  | [], _ :: _, _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], _, h => absurd h (fun e => Nat.noConfusion e)
  | a :: as, b :: bs, c, h => by
    have ih := add_val as bs ((a && b) || (c && xor a b)) (Nat.succ.inj h)
    have hb := bit_eq c a b
    show bv (xor c (xor a b)) + 2 * val (addBits ((a && b) || (c && xor a b)) as bs) +
        2 ^ (as.length + 1) * bv (cOut ((a && b) || (c && xor a b)) as bs) =
      (bv a + 2 * val as) + (bv b + 2 * val bs) + bv c
    rw [pow_succ2]
    generalize val (addBits ((a && b) || (c && xor a b)) as bs) = V at ih
    generalize bv (cOut ((a && b) || (c && xor a b)) as bs) = C at ih
    generalize 2 ^ as.length = P at ih
    generalize bv ((a && b) || (c && xor a b)) = K at ih hb
    generalize bv (xor c (xor a b)) = S at hb
    generalize val as = VA at ih
    generalize val bs = VB at ih
    generalize bv a = A at hb
    generalize bv b = B at hb
    generalize bv c = C0 at hb
    have e1 : S + 2 * V + 2 * P * C = S + 2 * (V + P * C) := by lib_nat
    rw [e1, ih]
    have e2 : S + 2 * (VA + VB + K) = (S + 2 * K) + 2 * VA + 2 * VB := by lib_nat
    rw [e2, hb]
    lib_nat

/-- With no carry out, the output is the exact sum. -/
theorem add_exact (as bs : List Bool) (c : Bool) (h : as.length = bs.length) (hc : cOut c as bs = false) :
    val (addBits c as bs) = val as + val bs + bv c := by
  have e := add_val as bs c h
  rw [hc] at e
  exact (Nat.add_zero _).symm.trans ((congrArg (fun t => val (addBits c as bs) + t) (Nat.mul_zero _)).symm.trans e)

end Found.Pnp2873

#print axioms Found.Pnp2873.bit_eq
#print axioms Found.Pnp2873.pow_succ2
#print axioms Found.Pnp2873.add_val
#print axioms Found.Pnp2873.add_exact
