/-
  T330 generated piece Sn3521 (gen_seedless.py from found/Nc3521, seedless count of Pnp3613/Pnp3614). found/Sn3521 -- H67 route (i), near-linear decider, step 8f-4h: the round state bound is quadratic.
  LmaxF n L l hh k I P0n N (Pnp3449, the length bound of every round state) is, in closed form,
  4I + 4k + 4hh + 8lL + 4l + 8n + 8L + 40p + 16pk + 72 with p = P0n + N (lmaxF_eq). Hence it is at most 168 S^2 for
  any S >= 1 bounding n, L, l, hh, k, I and p (lmaxF_le): the sizes Y of dec_runK (Pnp3517) are polynomial in the sum of
  the parameters.
    * lmaxF_eq, sum_le, lmaxF_le.
  CIC dependence: none.
-/
import found.Sn3449
import lib.Semi
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3521
set_option autoImplicit false
open Found.Sn3449 (LmaxF LSn)
open Found.Sn3447 (cspL)

theorem lmaxF_eq (n L l hh k I P0n N : Nat) :
    LmaxF n L l hh k I P0n N =
      4 * I + 4 * k + 4 * hh + 8 * (l * L) + 4 * l + 8 * n + 8 * L + 40 * (P0n + N) + 16 * ((P0n + N) * k) + 72 := by
  show LSn (cspL n L l hh (P0n + N) ((P0n + N) * (4 * k + 8))) I (I + 1) k = _
  show (I + 1) + (I + 1) + 2 + (k + k + 2 + (k + k + 2 + (cspL n L l hh (P0n + N) ((P0n + N) * (4 * k + 8)) +
    cspL n L l hh (P0n + N) ((P0n + N) * (4 * k + 8)) + 2 + (I + I + 2 + (1 + 1 + 2 + 0))))) = _
  show (I + 1) + (I + 1) + 2 + (k + k + 2 + (k + k + 2 + ((hh + hh + 2 + (l * L + l * L + 2 + (l + l + 2 +
    (((n + 1) + (n + 1) + 2 + (L + L + 2 + ((P0n + N) + (P0n + N) + 2 + (P0n + N) * (4 * k + 8)))) +
      ((n + 1) + (n + 1) + 2 + (L + L + 2 + ((P0n + N) + (P0n + N) + 2 + (P0n + N) * (4 * k + 8)))) + 2 +
      ((l * L + 1) + (l * L + 1) + 2 + 0))))) +
    (hh + hh + 2 + (l * L + l * L + 2 + (l + l + 2 +
    (((n + 1) + (n + 1) + 2 + (L + L + 2 + ((P0n + N) + (P0n + N) + 2 + (P0n + N) * (4 * k + 8)))) +
      ((n + 1) + (n + 1) + 2 + (L + L + 2 + ((P0n + N) + (P0n + N) + 2 + (P0n + N) * (4 * k + 8)))) + 2 +
      ((l * L + 1) + (l * L + 1) + 2 + 0))))) + 2 + (I + I + 2 + (1 + 1 + 2 + 0))))) = _
  generalize P0n + N = p
  generalize l * L = q
  lib_nat

theorem sum_le (Q a1 a2 a3 a4 a5 a6 a7 a8 a9 : Nat) (h1 : a1 <= Q) (h2 : a2 <= Q) (h3 : a3 <= Q) (h4 : a4 <= Q)
    (h5 : a5 <= Q) (h6 : a6 <= Q) (h7 : a7 <= Q) (h8 : a8 <= Q) (h9 : a9 <= Q) (h0 : 1 <= Q) :
    4 * a1 + 4 * a2 + 4 * a3 + 8 * a4 + 4 * a5 + 8 * a6 + 8 * a7 + 40 * a8 + 16 * a9 + 72 <= 168 * Q := by
  have e : 168 * Q = 4 * Q + 4 * Q + 4 * Q + 8 * Q + 4 * Q + 8 * Q + 8 * Q + 40 * Q + 16 * Q + 72 * Q := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h1) (Nat.mul_le_mul_left 4 h2))
    (Nat.mul_le_mul_left 4 h3)) (Nat.mul_le_mul_left 8 h4)) (Nat.mul_le_mul_left 4 h5)) (Nat.mul_le_mul_left 8 h6))
    (Nat.mul_le_mul_left 8 h7)) (Nat.mul_le_mul_left 40 h8)) (Nat.mul_le_mul_left 16 h9))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 72).symm) (Nat.mul_le_mul_left 72 h0))

/-- **the round state bound is quadratic in a common bound S of the parameters.** -/
theorem lmaxF_le (n L l hh k I P0n N S : Nat) (hS : 1 <= S) (hn : n <= S) (hL : L <= S) (hl : l <= S) (hhh : hh <= S)
    (hk : k <= S) (hI : I <= S) (hp : P0n + N <= S) :
    LmaxF n L l hh k I P0n N <= 168 * (S * S) := by
  have sq : forall a, a <= S -> a <= S * S := fun a ha =>
    Nat.le_trans ha (Nat.le_trans (Nat.le_of_eq (Nat.mul_one S).symm) (Nat.mul_le_mul_left S hS))
  rw [lmaxF_eq]
  exact sum_le (S * S) I k hh (l * L) l n L (P0n + N) ((P0n + N) * k) (sq I hI) (sq k hk) (sq hh hhh)
    (Nat.mul_le_mul hl hL) (sq l hl) (sq n hn) (sq L hL) (sq _ hp) (Nat.mul_le_mul hp hk)
    (Nat.mul_le_mul hS hS)

end Found.Sn3521

#print axioms Found.Sn3521.lmaxF_eq
#print axioms Found.Sn3521.sum_le
#print axioms Found.Sn3521.lmaxF_le
