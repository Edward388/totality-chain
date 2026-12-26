/-
  T330 piece 3024. found/Pnp3024 -- H67 route (i), MagU piece MU0b: binary addition of bit lists.
  Two bit lists of the same length (most significant bit first, valB of Pnp3022) are added by one right fold that
  carries from the low end: addR returns the carry and the sum bits, each position through the full adder fa.
  addL a b = carry :: sum has one more bit, and its value is the sum of the values (addL_val), so numbers up to N
  are added in O(lg N) list steps.
    * fa, fa_val, addC, addR, rearr, addR_val, addL, addL_len, addL_val.
  CIC dependence: none.
-/
import lib.Semi
import found.Pnp3022
namespace Found.Pnp3024
set_option autoImplicit false
open Found.Pnp2995 (pow_succ2)
open Found.Pnp3022 (bv valB)

/-- the full adder: (carry, sum bit). -/
def fa : Bool -> Bool -> Bool -> Bool × Bool
  | false, false, false => (false, false)
  | false, false, true => (false, true)
  | false, true, false => (false, true)
  | true, false, false => (false, true)
  | false, true, true => (true, false)
  | true, false, true => (true, false)
  | true, true, false => (true, false)
  | true, true, true => (true, true)

theorem fa_val (W : Nat) : forall x y c : Bool,
    bv (fa x y c).1 (W + W) + bv (fa x y c).2 W = bv x W + bv y W + bv c W
  | false, false, false => rfl
  | false, false, true => rfl
  | false, true, false => rfl
  | true, false, false => by show 0 + W = W + 0 + 0; rw [Nat.zero_add]; rfl
  | false, true, true => by show W + W + 0 = 0 + W + W; rw [Nat.zero_add]; rfl
  | true, false, true => rfl
  | true, true, false => rfl
  | true, true, true => rfl

/-- put one sum bit in front of a partial result. -/
def addC (x y : Bool) (p : Bool × List Bool) : Bool × List Bool :=
  ((fa x y p.1).1, (fa x y p.1).2 :: p.2)

/-- the sum from the low end: (carry out, sum bits). -/
def addR : List Bool -> List Bool -> Bool × List Bool
  | [], [] => (false, [])
  | [], _ :: _ => (false, [])
  | _ :: _, [] => (false, [])
  | x :: a, y :: b => addC x y (addR a b)

theorem rearr (X Y P V Sa Sb C S : Nat) (h1 : C + S = X + Y + P) (h2 : P + V = Sa + Sb) :
    C + (S + V) = X + Sa + (Y + Sb) := by
  rw [← Nat.add_assoc, h1, Nat.add_assoc, h2]
  lib_nat

theorem addR_val : forall a b : List Bool, a.length = b.length ->
    (addR a b).2.length = a.length /\ bv (addR a b).1 (2 ^ a.length) + valB (addR a b).2 = valB a + valB b
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    have hl : a.length = b.length := Nat.succ.inj h
    have ih := addR_val a b hl
    refine ⟨?_, ?_⟩
    · show (addR a b).2.length + 1 = a.length + 1
      rw [ih.1]
    · show bv (fa x y (addR a b).1).1 (2 ^ (a.length + 1)) +
          (bv (fa x y (addR a b).1).2 (2 ^ (addR a b).2.length) + valB (addR a b).2) =
          (bv x (2 ^ a.length) + valB a) + (bv y (2 ^ b.length) + valB b)
      rw [ih.1, pow_succ2, ← hl]
      exact rearr _ _ _ _ _ _ _ _ (fa_val _ x y _) ih.2

/-- the sum of two bit lists of the same length, one bit longer. -/
def addL (a b : List Bool) : List Bool := (addR a b).1 :: (addR a b).2

theorem addL_len (a b : List Bool) (h : a.length = b.length) : (addL a b).length = a.length + 1 := by
  show (addR a b).2.length + 1 = a.length + 1
  rw [(addR_val a b h).1]

/-- **binary addition is correct.** -/
theorem addL_val (a b : List Bool) (h : a.length = b.length) : valB (addL a b) = valB a + valB b := by
  show bv (addR a b).1 (2 ^ (addR a b).2.length) + valB (addR a b).2 = valB a + valB b
  rw [(addR_val a b h).1]
  exact (addR_val a b h).2

end Found.Pnp3024

#print axioms Found.Pnp3024.fa_val
#print axioms Found.Pnp3024.rearr
#print axioms Found.Pnp3024.addR_val
#print axioms Found.Pnp3024.addL_len
#print axioms Found.Pnp3024.addL_val
