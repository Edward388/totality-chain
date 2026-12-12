/-
  T330 piece 569. found/Pnp569 -- summing leaf counts over depths (route W, algorithmic side:
  the arithmetic that turns the depth-by-depth leaf bounds of Pnp568 into a bound on all leaves).

  If a_s (2c)^s <= B c^s with c >= 1 then a_s 2^s <= B (halve). If a_s 2^s <= B for every s, the
  partial sums satisfy
      (a_0 + ... + a_S) 2^S + B <= B 2^(S+1)                           (geo_sum),
  so a_0 + ... + a_S <= 2 B: with d >= 32 w l in Pnp568.leaf_ratio, the adaptive tree has on
  average at most 2^(m+1) leaves.
    * sumTo; geo_step, geo_sum, halve.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp374
import found.Pnp101
import found.Pnp155
import lib.Semi

namespace Found.Pnp569

/-- a 0 + ... + a S. -/
def sumTo (a : Nat -> Nat) : Nat -> Nat
  | 0 => a 0
  | S + 1 => sumTo a S + a (S + 1)

theorem geo_step (X y P B : Nat) (ih : X * P + B <= B * (P * 2)) (hs : y * (P * 2) <= B) :
    (X + y) * (P * 2) + B <= B * (P * 2 * 2) := by
  have e1 : (X + y) * (P * 2) + B = (X * P + B) + X * P + y * (P * 2) := by lib_nat
  have e2 : (X * P + B) + X * P + B = (X * P + B) + (X * P + B) := by lib_nat
  have e3 : B * (P * 2) + B * (P * 2) = B * (P * 2 * 2) := by lib_nat
  rw [e1, ← e3]
  have h1 : (X * P + B) + X * P + y * (P * 2) <= (X * P + B) + X * P + B := Nat.add_le_add_left hs _
  rw [e2] at h1
  exact Nat.le_trans h1 (Nat.add_le_add ih ih)

theorem geo_sum (a : Nat -> Nat) (B : Nat) (h : forall s, a s * 2 ^ s <= B) :
    forall S, sumTo a S * 2 ^ S + B <= B * 2 ^ (S + 1)
  | 0 => by
    have h0 : a 0 * 1 <= B := h 0
    have e0 : a 0 * 1 = a 0 := Nat.mul_one (a 0)
    rw [e0] at h0
    show a 0 * 1 + B <= B * (1 * 2)
    have e1 : a 0 * 1 + B = a 0 + B := by rw [e0]
    have e2 : B * (1 * 2) = B + B := by lib_nat
    rw [e1, e2]
    exact Nat.add_le_add_right h0 B
  | S + 1 => geo_step (sumTo a S) (a (S + 1)) (2 ^ S) B (geo_sum a B h S) (h (S + 1))

theorem halve (x B c s : Nat) (hc : 1 <= c) (h : x * (2 * c) ^ s <= B * c ^ s) : x * 2 ^ s <= B := by
  rw [Found.Pnp374.mul_pow'] at h
  have e : forall P Q : Nat, x * (P * Q) = (x * P) * Q := by intro P Q; lib_nat
  rw [e] at h
  exact Found.Pnp101.cancel_r (Found.Pnp155.pos_pow c hc s) h

end Found.Pnp569

#print axioms Found.Pnp569.geo_step
#print axioms Found.Pnp569.geo_sum
#print axioms Found.Pnp569.halve
