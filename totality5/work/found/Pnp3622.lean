/-
  T330 piece 3622. found/Pnp3622 -- H67 route (i), step 8f-8b (path P6, wrapping as MagU): the circuit sizes are
  powers of the table log.
  With lg = n + 1, s0 = lg^a (pPow_eq) and the decider's k = 2n + 3, h = n + 1, both the size bound
  3 + k L + 3 (h + 1) k of the no direction and the vote size L are at most (n+2)^(2a+7) (size_le, L_le). Writing
  X = n + 2 and P = X^a: s0 <= P, 2 s0 + 1 <= 3 P, lg + s0 <= 2 X P, so L <= 6 X P^2, and the whole bound is at most
  19 X^2 P^2 <= 32 X^2 P^2 <= X^(2a+7). So the no instances NEx (2a+7) give both no-circuit hypotheses.
    * pPow_eq, one_le_pow, sq_two, Lbd, size_le, L_le.
  CIC dependence: none.
-/
import found.Pnp3618
import found.Pnp2670
import found.Pnp2610
import found.Owf12
import found.Owf48
import lib.Semi
namespace Found.Pnp3622
set_option autoImplicit false
open Found.Pnp3 (pe)
open Found.Pnp3618 (pPow pS pL)

theorem pPow_eq (x : Nat) : forall a : Nat, pe (pPow a) x = x ^ a
  | 0 => rfl
  | a + 1 => by
    show pe (pPow a) x * x = x ^ a * x
    rw [pPow_eq x a]

theorem one_le_pow (X : Nat) (hX : 1 <= X) (a : Nat) : 1 <= X ^ a := Found.Pnp2610.pow_mono X hX 0 a (Nat.zero_le a)

theorem g1 (P : Nat) (hP : 1 <= P) (s : Nat) (hs : s <= P) : 2 * s + 1 <= 3 * P := by
  have e : 3 * P = 2 * P + P := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 hs) hP

theorem g2 (X P : Nat) (hX : 1 <= X) (hP : 1 <= P) (m s : Nat) (hm : m <= X) (hs : s <= P) : m + s <= 2 * (X * P) := by
  have e : 2 * (X * P) = X * P + X * P := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.le_trans hm (Nat.le_mul_of_pos_right X hP)) (Nat.le_trans hs (Nat.le_mul_of_pos_left P hX))

/-- the vote size L <= 6 X P^2. -/
theorem Lbd (a n : Nat) : pe (pL a) (n + 1) <= 6 * (n + 2) * ((n + 2) ^ a * (n + 2) ^ a) := by
  have hX : 1 <= n + 2 := Nat.succ_pos _
  have hP := one_le_pow (n + 2) hX a
  have hs : pe (pS a) (n + 1) <= (n + 2) ^ a := by
    show pe (pPow a) (n + 1) <= _
    rw [pPow_eq]
    exact Found.Pnp2670.pow_mono (n + 1) (n + 2) (Nat.le_succ _) a
  show (2 * pe (pS a) (n + 1) + 1) * ((n + 1) + pe (pS a) (n + 1)) <= _
  have h1 := g1 _ hP _ hs
  have h2 := g2 (n + 2) ((n + 2) ^ a) hX hP (n + 1) _ (Nat.le_succ _) hs
  refine Nat.le_trans (Nat.mul_le_mul h1 h2) (Nat.le_of_eq ?_)
  generalize (n + 2) ^ a = P
  generalize n + 2 = X
  lib_nat

theorem g3 (X P L : Nat) (hX : 2 <= X) (hL : L <= 6 * X * (P * P)) (hP : 1 <= P) (k : Nat) (hk : k <= 2 * X) :
    3 + k * L + 3 * X * k <= 32 * (X * X * (P * P)) := by
  have hXX : 4 <= X * X := Nat.mul_le_mul hX hX
  have hPP : 1 <= P * P := Nat.mul_le_mul hP hP
  have a1 : k * L <= 2 * X * (6 * X * (P * P)) := Nat.mul_le_mul hk hL
  have a2 : 3 * X * k <= 3 * X * (2 * X) := Nat.mul_le_mul_left _ hk
  have a3 : 3 <= X * X * (P * P) := Nat.le_trans (Nat.le_trans (Nat.le_succ 3) hXX) (Nat.le_mul_of_pos_right _ hPP)
  have a4 : 3 * X * (2 * X) <= 6 * (X * X * (P * P)) := by
    have e : 3 * X * (2 * X) = 6 * (X * X) := by lib_nat
    rw [e]
    exact Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_right _ hPP)
  have e2 : 2 * X * (6 * X * (P * P)) = 12 * (X * X * (P * P)) := by lib_nat
  rw [e2] at a1
  generalize X * X * (P * P) = Q at a1 a3 a4
  have e3 : 32 * Q = Q + 12 * Q + 6 * Q + 13 * Q := by lib_nat
  rw [e3]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add a3 a1) (Nat.le_trans a2 a4)) (Nat.le_add_right _ _)

theorem pw5 (X : Nat) (hX : 2 <= X) : 32 <= X * X * X * X * X := by
  have h : 2 * 2 * 2 * 2 * 2 <= X * X * X * X * X :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX hX) hX) hX) hX
  exact h

theorem g4 (X P : Nat) (hX : 2 <= X) : 32 * (X * X * (P * P)) <= X * X * X * X * X * (X * X * (P * P)) :=
  Nat.mul_le_mul_right _ (pw5 X hX)

theorem powX (X a : Nat) : X * X * X * X * X * (X * X * (X ^ a * X ^ a)) = X ^ (2 * a + 7) := by
  have e1 : X ^ a * X ^ a = X ^ (a + a) := (Found.Owf12.pow_add' X a a).symm
  have e2 : X ^ (2 * a + 7) = X ^ (a + a) * X ^ 7 := by
    have e : 2 * a + 7 = (a + a) + 7 := by lib_nat
    rw [e]
    exact Found.Owf12.pow_add' X (a + a) 7
  rw [e1, e2]
  show _ = X ^ (a + a) * (1 * X * X * X * X * X * X * X)
  generalize X ^ (a + a) = Q
  lib_nat

/-- **the size bound of the no direction is at most (n+2)^(2a+7).** -/
theorem size_le (a n : Nat) :
    3 + (2 * n + 3) * pe (pL a) (n + 1) + 3 * ((n + 1) + 1) * (2 * n + 3) <= (n + 2) ^ (2 * a + 7) := by
  have hX : 2 <= n + 2 := Nat.le_add_left 2 n
  have hk : 2 * n + 3 <= 2 * (n + 2) := by
    have e : 2 * (n + 2) = 2 * n + 3 + 1 := by lib_nat
    rw [e]
    exact Nat.le_succ _
  have h := g3 (n + 2) ((n + 2) ^ a) (pe (pL a) (n + 1)) hX (Lbd a n) (one_le_pow _ (Nat.succ_pos _) a) (2 * n + 3) hk
  rw [← powX (n + 2) a]
  exact Nat.le_trans h (g4 _ _ hX)

/-- **the vote size is at most (n+2)^(2a+7).** -/
theorem L_le (a n : Nat) : pe (pL a) (n + 1) <= (n + 2) ^ (2 * a + 7) := by
  have hX : 2 <= n + 2 := Nat.le_add_left 2 n
  have hP := one_le_pow (n + 2) (Nat.succ_pos _) a
  have h1 : pe (pL a) (n + 1) <= 32 * ((n + 2) * (n + 2) * ((n + 2) ^ a * (n + 2) ^ a)) := by
    refine Nat.le_trans (Lbd a n) ?_
    have e : 6 * (n + 2) * ((n + 2) ^ a * (n + 2) ^ a) <= 32 * ((n + 2) * ((n + 2) ^ a * (n + 2) ^ a)) := by
      have e2 : 6 * (n + 2) * ((n + 2) ^ a * (n + 2) ^ a) = 6 * ((n + 2) * ((n + 2) ^ a * (n + 2) ^ a)) := by
        generalize (n + 2) ^ a = P
        generalize n + 2 = X
        lib_nat
      rw [e2]
      exact Nat.mul_le_mul_right _ (Found.Owf48.ble_t _ _ rfl)
    refine Nat.le_trans e (Nat.mul_le_mul_left 32 ?_)
    have e3 : (n + 2) * (n + 2) * ((n + 2) ^ a * (n + 2) ^ a) = (n + 2) * ((n + 2) * ((n + 2) ^ a * (n + 2) ^ a)) := by
      generalize (n + 2) ^ a = P
      generalize n + 2 = X
      lib_nat
    rw [e3]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [← powX (n + 2) a]
  exact Nat.le_trans h1 (g4 _ _ hX)

end Found.Pnp3622

#print axioms Found.Pnp3622.pPow_eq
#print axioms Found.Pnp3622.one_le_pow
#print axioms Found.Pnp3622.g1
#print axioms Found.Pnp3622.g2
#print axioms Found.Pnp3622.Lbd
#print axioms Found.Pnp3622.g3
#print axioms Found.Pnp3622.pw5
#print axioms Found.Pnp3622.g4
#print axioms Found.Pnp3622.powX
#print axioms Found.Pnp3622.size_le
#print axioms Found.Pnp3622.L_le
