/-
  T330 piece 416. found/Pnp416 -- parity of every number of bits from Pnp415: the first step of the
  depth induction may take more fixed variables (route W: fifty-eighth piece).

  The condition of Pnp413.Ok only grows easier when d grows (pow_le'), so the parameter list P2
  that adds e extra fixed variables to the first step of Pnp415.P is admissible for every e
  (ok_P2). Hence a layered circuit of depth t + 1 with at most 2^(r+1) leaves and consistent leaf
  terms of width at most w does not compute parity of n bits for any n >= N = K r q w (t + 1) +
  (r + 1) (parity_all), and N <= (16 (r + 1) + 2)^(t+1) (q + r + 1) when w <= r + 1 (Pnp415.K_bound).
    * pow_le', P2, ok_P2, parity_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp415

namespace Found.Pnp416

open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp413 (Ok nEnd wEnd LW)
open Found.Pnp217 (parN)
open Found.Pnp414 (ac0_parity)
open Found.Pnp415 (K P pow_lt' two_pow_mul ok_P nEnd_P wEnd_P len_P)

theorem pow_le' (a b : Nat) (h : a <= b) : forall s : Nat, a ^ s <= b ^ s
  | 0 => Nat.le_refl 1
  | s + 1 => Nat.mul_le_mul (pow_le' a b h s) h

/-- Pnp415.P with e more fixed variables at the first step. -/
def P2 (r q w t e : Nat) : List (Nat × Nat × Nat) :=
  (K r q r t, r, 2 * (8 * w * (K r q r t + (r + 1))) + 1 + e) :: P r q r t

theorem ok_P2 (L r q : Nat) (hL : L <= 2 ^ (r + 1)) (t w e : Nat) :
    Ok L (K r q w (t + 1) + (r + 1) + e) w (P2 r q w t e) := by
  refine ⟨?_, ?_, ok_P L r q hL t r⟩
  · show K r q r t + (2 * (8 * w * (K r q r t + (r + 1))) + 1) + (r + 1) + e =
      K r q r t + (r + 1) + (2 * (8 * w * (K r q r t + (r + 1))) + 1 + e)
    rw [Nat.add_right_comm (K r q r t), Nat.add_assoc (K r q r t + (r + 1))]
  · show L * (8 * w * (K r q r t + (r + 1))) ^ (r + 1) <
      (2 * (8 * w * (K r q r t + (r + 1))) + 1 + e) ^ (r + 1)
    exact Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.mul_le_mul_right _ hL) (Nat.le_of_eq (two_pow_mul _ (r + 1))))
        (pow_lt' _ _ (Nat.lt_succ_self _) r))
      (pow_le' _ _ (Nat.le_add_right _ e) (r + 1))

/-- No layered circuit of depth t + 1 with at most 2^(r+1) leaves and consistent leaf terms of
  width at most w computes parity of n bits, for any n >= K r q w (t + 1) + (r + 1). -/
theorem parity_all (r q t w e : Nat) (bb : Bool) (f : LC)
    (hl : Lay (t + 1) bb f) (hP : AllT (LW (K r q w (t + 1) + (r + 1) + e) w) f)
    (hL : (lvD f).length <= 2 ^ (r + 1))
    (hf : forall a, evC a f = parN a (K r q w (t + 1) + (r + 1) + e)) : False := by
  have hl' : Lay (P2 r q w t e).length bb f := by
    show Lay ((P r q r t).length + 1) bb f
    rw [len_P]; exact hl
  refine ac0_parity (2 ^ (r + 1)) bb (P2 r q w t e) _ w f hl' hP hL
    (ok_P2 _ r q (Nat.le_refl _) t w e) ?_ hf
  show wEnd r (P r q r t) < nEnd (K r q r t + (r + 1)) (P r q r t)
  rw [nEnd_P]
  cases t with
  | zero => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_left _ q)
  | succ t =>
    rw [wEnd_P]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_left _ q)

end Found.Pnp416

#print axioms Found.Pnp416.pow_le'
#print axioms Found.Pnp416.ok_P2
#print axioms Found.Pnp416.parity_all
