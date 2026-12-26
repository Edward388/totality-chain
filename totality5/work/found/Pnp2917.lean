/-
  T330 piece 2917. found/Pnp2917 -- cell 3, step C2e-2: comparison and subtraction by one addition.
  notL flips every bit, so val (notL m) + val m + 1 = 2 ^ |m| (val_notL). Adding r and notL m with carry-in true on
  words of the same width W gives r + 2 ^ W - m: its carry out is exactly [val m <= val r] (sub_cout), and when
  val m <= val r its W low bits are val r - val m (sub_val). The adder addP of Pnp2881 thus compares and subtracts in
  one pass; this is the step red m v of the long division (Pnp2916).
    * notL, len_notL, val_notL, len_add, val_lt, sub_core, sub_cout, sub_val.
  CIC dependence: none.
-/
import found.Pnp2873
import found.Pnp2872
import lib.Semi
import lib.acc.AccBMod
namespace Found.Pnp2917
set_option autoImplicit false
open Found.Pnp2872 (addBits)
open Found.Pnp2873 (bv val cOut add_val pow_succ2)

def notL : List Bool -> List Bool
  | [] => []
  | b :: l => (!b) :: notL l

theorem len_notL : forall (l : List Bool), (notL l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (fun t => t + 1) (len_notL l)

theorem bit_not (b : Bool) : bv (!b) + bv b = 1 := by
  cases b <;> rfl

theorem val_notL : forall (l : List Bool), val (notL l) + val l + 1 = 2 ^ l.length
  | [] => rfl
  | b :: l => by
    show bv (!b) + 2 * val (notL l) + (bv b + 2 * val l) + 1 = 2 ^ (l.length + 1)
    rw [pow_succ2, ← val_notL l]
    have e := bit_not b
    generalize bv (!b) = x at e
    generalize bv b = y at e
    generalize val (notL l) = u
    generalize val l = v
    rw [← e]
    lib_nat

theorem len_add : forall (c : Bool) (as bs : List Bool), as.length = bs.length -> (addBits c as bs).length = as.length
  | _, [], _, _ => rfl
  | _, _ :: _, [], h => Nat.noConfusion h
  | _, _ :: as, _ :: bs, h => congrArg (fun t => t + 1) (len_add _ as bs (Nat.succ.inj h))

theorem bv_le1 : forall (b : Bool), bv b <= 1
  | false => Nat.zero_le 1
  | true => Nat.le_refl 1

theorem val_lt : forall (l : List Bool), val l < 2 ^ l.length
  | [] => Nat.le_refl 1
  | b :: l => by
    show bv b + 2 * val l < 2 ^ (l.length + 1)
    rw [pow_succ2]
    have h1 : val l + 1 <= 2 ^ l.length := val_lt l
    have h2 : bv b + 2 * val l + 1 <= 2 * (val l + 1) := by
      have h3 : bv b + 2 * val l + 1 <= 1 + 2 * val l + 1 := Nat.add_le_add_right (Nat.add_le_add_right (bv_le1 b) _) 1
      refine Nat.le_trans h3 (Nat.le_of_eq ?_)
      generalize val l = v
      lib_nat
    exact Nat.le_trans h2 (Nat.mul_le_mul_left 2 h1)

/-- **the sum, the carry and m: S + 2^W * carry + M = R + 2^W.** -/
theorem sub_core (r m : List Bool) (h : r.length = m.length) :
    val (addBits true r (notL m)) + 2 ^ r.length * bv (cOut true r (notL m)) + val m = val r + 2 ^ r.length := by
  have hl : r.length = (notL m).length := by rw [len_notL]; exact h
  have e1 := add_val r (notL m) true hl
  have e2 := val_notL m
  rw [← h] at e2
  rw [e1, ← e2]
  show val r + val (notL m) + 1 + val m = val r + (val (notL m) + val m + 1)
  generalize val r = a
  generalize val (notL m) = b
  generalize val m = c
  lib_nat

/-- **the carry out is [val m <= val r].** -/
theorem sub_cout (r m : List Bool) (h : r.length = m.length) :
    cOut true r (notL m) = Nat.ble (val m) (val r) := by
  have e := sub_core r m h
  have hs := val_lt (addBits true r (notL m))
  rw [len_add true r (notL m) (by rw [len_notL]; exact h)] at hs
  cases hc : cOut true r (notL m) with
  | true =>
    rw [hc] at e
    have e' : val (addBits true r (notL m)) + val m + 2 ^ r.length = val r + 2 ^ r.length := by
      rw [← e]
      show _ = val (addBits true r (notL m)) + 2 ^ r.length * 1 + val m
      rw [Nat.mul_one]
      generalize val (addBits true r (notL m)) = a
      generalize val m = c
      generalize 2 ^ r.length = p
      lib_nat
    have e3 : val (addBits true r (notL m)) + val m = val r := LibAccBMod.add_cancel_r e'
    exact (Nat.ble_eq_true_of_le (e3 ▸ Nat.le_add_left (val m) _)).symm
  | false =>
    rw [hc] at e
    have e' : val (addBits true r (notL m)) + val m = val r + 2 ^ r.length := by
      rw [← e]
      show _ = val (addBits true r (notL m)) + 2 ^ r.length * 0 + val m
      rw [Nat.mul_zero, Nat.add_zero]
    cases hb : Nat.ble (val m) (val r) with
    | false => rfl
    | true =>
      have hle : val m <= val r := Nat.le_of_ble_eq_true hb
      have h4 : val (addBits true r (notL m)) + val m < 2 ^ r.length + val r := Nat.add_lt_add_of_lt_of_le hs hle
      rw [e', Nat.add_comm (val r)] at h4
      exact absurd h4 (Nat.lt_irrefl _)

/-- **when val m <= val r the sum is val r - val m.** -/
theorem sub_val (r m : List Bool) (h : r.length = m.length) (hle : val m <= val r) :
    val (addBits true r (notL m)) + val m = val r := by
  have e := sub_core r m h
  rw [sub_cout r m h, Nat.ble_eq_true_of_le hle] at e
  have e' : val (addBits true r (notL m)) + val m + 2 ^ r.length = val r + 2 ^ r.length := by
    rw [← e]
    show _ = val (addBits true r (notL m)) + 2 ^ r.length * 1 + val m
    rw [Nat.mul_one]
    generalize val (addBits true r (notL m)) = a
    generalize val m = c
    generalize 2 ^ r.length = p
    lib_nat
  exact LibAccBMod.add_cancel_r e'

end Found.Pnp2917

#print axioms Found.Pnp2917.len_notL
#print axioms Found.Pnp2917.bit_not
#print axioms Found.Pnp2917.val_notL
#print axioms Found.Pnp2917.len_add
#print axioms Found.Pnp2917.bv_le1
#print axioms Found.Pnp2917.val_lt
#print axioms Found.Pnp2917.sub_core
#print axioms Found.Pnp2917.sub_cout
#print axioms Found.Pnp2917.sub_val
