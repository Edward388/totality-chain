/-
  T330 piece 2399. found/Pnp2399 -- a polynomial bound on the power clock (cell 3, step (S0')).

  powB k r n (Pnp2391) is the step bound of the power clock. pow_pos: (n + 1)^k = q + 1 for some q. powB_le:
  powB k r n <= k (r (n + 1)^k (7n + 12) + 4), by induction on k with r general; each step uses two identities in
  the atoms r, n, q.
    * pow_pos, pb_a, pb_b, powB_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2398
import lib.Semi

namespace Found.Pnp2399

set_option autoImplicit false

open Found.Pnp2391 (powB)

theorem pow_pos (n : Nat) : forall k : Nat, Exists fun q => (n + 1) ^ k = q + 1
  | 0 => Exists.intro 0 rfl
  | k + 1 => by
    obtain ⟨q, hq⟩ := pow_pos n k
    refine Exists.intro (q * n + q + n) ?_
    show (n + 1) ^ k * (n + 1) = q * n + q + n + 1
    rw [hq]
    lib_nat

theorem pb_a (r n q : Nat) : r * (7 * n + 12) + 4 <= r * ((q + 1) * (n + 1)) * (7 * n + 12) + 4 := by
  have e : r * ((q + 1) * (n + 1)) * (7 * n + 12) + 4 = r * (7 * n + 12) + 4 + r * (q * n + q + n) * (7 * n + 12) := by
    lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem pb_b (r n q : Nat) : r * n * (q + 1) * (7 * n + 12) <= r * ((q + 1) * (n + 1)) * (7 * n + 12) := by
  have e : r * ((q + 1) * (n + 1)) * (7 * n + 12) = r * n * (q + 1) * (7 * n + 12) + r * (q + 1) * (7 * n + 12) := by
    lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem powB_le (n : Nat) : forall (k r : Nat), powB k r n <= k * (r * (n + 1) ^ k * (7 * n + 12) + 4)
  | 0, _ => Nat.zero_le _
  | k + 1, r => by
    have ih := powB_le n k (r * n)
    obtain ⟨q, hq⟩ := pow_pos n k
    rw [hq] at ih
    show r * (7 * n + 12) + 4 + powB k (r * n) n <= (k + 1) * (r * ((n + 1) ^ k * (n + 1)) * (7 * n + 12) + 4)
    rw [hq]
    have e : (k + 1) * (r * ((q + 1) * (n + 1)) * (7 * n + 12) + 4) =
        (r * ((q + 1) * (n + 1)) * (7 * n + 12) + 4) + k * (r * ((q + 1) * (n + 1)) * (7 * n + 12) + 4) := by lib_nat
    rw [e]
    exact Nat.add_le_add (pb_a r n q)
      (Nat.le_trans ih (Nat.mul_le_mul_left k (Nat.add_le_add_right (pb_b r n q) 4)))

end Found.Pnp2399

#print axioms Found.Pnp2399.pow_pos
#print axioms Found.Pnp2399.pb_a
#print axioms Found.Pnp2399.pb_b
#print axioms Found.Pnp2399.powB_le
