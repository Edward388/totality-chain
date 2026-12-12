/-
  T330 piece 415. found/Pnp415 -- concrete parameters for the depth induction: parity is not
  computed by layered circuits with few leaves (route W: fifty-seventh piece).

  For s = r + 1 and a final count q + s of variables, the parameter list P r q w t takes, at each
  step, d = 2 (8 w (K + s)) + 1 where K + s variables are kept (K r q w t). With at most 2^s
  leaves the condition of Pnp413.Ok holds at every step (ok_P: L x^s <= (2x)^s < (2x + 1)^s), the
  final width is r and the final count is q + s, so a layered circuit of depth t + 1 with at most
  2^(r+1) leaves and consistent leaf terms of width at most w does not compute parity of
  K r q w (t + 1) + (r + 1) bits (parity_num). For w <= r + 1 this number is at most
  (16 (r + 1) + 2)^(t+1) (q + r + 1) (K_bound).
    * K, P, pow_lt', two_pow_mul, ok_P, nEnd_P, wEnd_P, len_P, K_bound, parity_num.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp414

namespace Found.Pnp415

open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp413 (Ok nEnd wEnd LW)
open Found.Pnp217 (parN)
open Found.Pnp414 (ac0_parity)

/-- Kept variables minus s before the last t steps, starting width w. -/
def K (r q : Nat) : Nat -> Nat -> Nat
  | _, 0 => q
  | w, t + 1 => K r q r t + (2 * (8 * w * (K r q r t + (r + 1))) + 1)

/-- The parameter list (k, r, d) of t steps, starting width w. -/
def P (r q : Nat) : Nat -> Nat -> List (Nat × Nat × Nat)
  | _, 0 => []
  | w, t + 1 => (K r q r t, r, 2 * (8 * w * (K r q r t + (r + 1))) + 1) :: P r q r t

theorem pow_lt' (a b : Nat) (h : a < b) : forall s : Nat, a ^ (s + 1) < b ^ (s + 1)
  | 0 => by
    show 1 * a < 1 * b
    rw [Nat.one_mul, Nat.one_mul]
    exact h
  | s + 1 => by
    show a ^ (s + 1) * a < b ^ (s + 1) * b
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt h))
      (Nat.mul_lt_mul_of_pos_right (pow_lt' a b h s) (Nat.lt_of_le_of_lt (Nat.zero_le a) h))

theorem two_pow_mul (x : Nat) (s : Nat) : 2 ^ s * x ^ s = (2 * x) ^ s :=
  (Found.Pnp374.mul_pow' 2 x s).symm

/-- With at most 2^(r+1) leaves the parameters are admissible. -/
theorem ok_P (L r q : Nat) (hL : L <= 2 ^ (r + 1)) : forall t w : Nat,
    Ok L (K r q w t + (r + 1)) w (P r q w t)
  | 0, _ => True.intro
  | t + 1, w => by
    refine ⟨?_, ?_, ok_P L r q hL t r⟩
    · show K r q r t + (2 * (8 * w * (K r q r t + (r + 1))) + 1) + (r + 1) =
        K r q r t + (r + 1) + (2 * (8 * w * (K r q r t + (r + 1))) + 1)
      exact Nat.add_right_comm _ _ _
    · show L * (8 * w * (K r q r t + (r + 1))) ^ (r + 1) <
        (2 * (8 * w * (K r q r t + (r + 1))) + 1) ^ (r + 1)
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.mul_le_mul_right _ hL) (Nat.le_of_eq (two_pow_mul _ (r + 1))))
        (pow_lt' _ _ (Nat.lt_succ_self _) r)

theorem nEnd_P (r q : Nat) : forall t w : Nat, nEnd (K r q w t + (r + 1)) (P r q w t) = q + (r + 1)
  | 0, _ => rfl
  | t + 1, _ => nEnd_P r q t r

theorem wEnd_P (r q : Nat) : forall t w : Nat, wEnd w (P r q w (t + 1)) = r
  | 0, _ => rfl
  | t + 1, _ => wEnd_P r q t r

theorem len_P (r q : Nat) : forall t w : Nat, (P r q w t).length = t
  | 0, _ => rfl
  | t + 1, _ => congrArg Nat.succ (len_P r q t r)

/-- The number of variables grows at most geometrically: for w <= r + 1,
  K + (r + 1) <= (16 (r + 1) + 2)^t (q + r + 1). -/
theorem K_bound (r q : Nat) : forall t w : Nat, w <= r + 1 ->
    K r q w t + (r + 1) <= (16 * (r + 1) + 2) ^ t * (q + (r + 1))
  | 0, _, _ => by
    show q + (r + 1) <= 1 * (q + (r + 1))
    rw [Nat.one_mul]
    exact Nat.le_refl _
  | t + 1, w, hw => by
    have ih := K_bound r q t r (Nat.le_succ r)
    have hN : 1 <= K r q r t + (r + 1) := Nat.le_trans (Nat.le_add_left 1 r) (Nat.le_add_left (r + 1) _)
    have h1 : K r q w (t + 1) + (r + 1) =
        (K r q r t + (r + 1)) + (16 * w * (K r q r t + (r + 1)) + 1) := by
      show K r q r t + (2 * (8 * w * (K r q r t + (r + 1))) + 1) + (r + 1) = _
      rw [Nat.add_right_comm, ← Found.Pnp99.mul_assoc' 2, ← Found.Pnp99.mul_assoc' 2]
    rw [h1]
    have h2 : 16 * w * (K r q r t + (r + 1)) <= (K r q r t + (r + 1)) * (16 * (r + 1)) := by
      rw [Nat.mul_comm (K r q r t + (r + 1))]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hw)
    have e : (K r q r t + (r + 1)) * (16 * (r + 1) + 2) =
        (K r q r t + (r + 1)) * (16 * (r + 1)) + (K r q r t + (r + 1)) + (K r q r t + (r + 1)) := by
      rw [Nat.mul_add, Nat.mul_two, ← Nat.add_assoc]
    have h3 : (K r q r t + (r + 1)) + (16 * w * (K r q r t + (r + 1)) + 1) <=
        (K r q r t + (r + 1)) * (16 * (r + 1) + 2) := by
      rw [e, Nat.add_comm (K r q r t + (r + 1)) (16 * w * (K r q r t + (r + 1)) + 1)]
      exact Nat.add_le_add_right (Nat.add_le_add h2 hN) _
    refine Nat.le_trans h3 ?_
    show _ <= (16 * (r + 1) + 2) ^ t * (16 * (r + 1) + 2) * (q + (r + 1))
    rw [Found.Pnp99.mul_assoc', Nat.mul_comm (16 * (r + 1) + 2) (q + (r + 1)), ← Found.Pnp99.mul_assoc']
    exact Nat.mul_le_mul_right _ ih

/-- A layered circuit of depth t + 1 with at most 2^(r+1) leaves and consistent leaf terms of
  width at most w on its variables does not compute parity of K r q w (t+1) + (r+1) bits. -/
theorem parity_num (r q t w : Nat) (bb : Bool) (f : LC)
    (hl : Lay (t + 1) bb f) (hP : AllT (LW (K r q w (t + 1) + (r + 1)) w) f)
    (hL : (lvD f).length <= 2 ^ (r + 1))
    (hf : forall a, evC a f = parN a (K r q w (t + 1) + (r + 1))) : False := by
  have hl' : Lay (P r q w (t + 1)).length bb f := by rw [len_P]; exact hl
  refine ac0_parity (2 ^ (r + 1)) bb (P r q w (t + 1)) _ w f hl' hP hL
    (ok_P _ r q (Nat.le_refl _) (t + 1) w) ?_ hf
  rw [nEnd_P, wEnd_P]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_left _ q)

end Found.Pnp415

#print axioms Found.Pnp415.pow_lt'
#print axioms Found.Pnp415.two_pow_mul
#print axioms Found.Pnp415.ok_P
#print axioms Found.Pnp415.nEnd_P
#print axioms Found.Pnp415.wEnd_P
#print axioms Found.Pnp415.len_P
#print axioms Found.Pnp415.K_bound
#print axioms Found.Pnp415.parity_num
