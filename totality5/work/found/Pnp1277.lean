/-
  T330 piece 1277. found/Pnp1277 -- a slowly growing segregator parameter (route (a)-2, step (viii),
  part (b1): with th r q = tw (3 (2q(r+1)) + 3), the threshold bound of Pnp1276, qOf r n is the
  largest q <= n with th r q <= n (0 if none), computed by structural recursion on the bound. It meets
  the threshold (qOf_th: th r (qOf r n) <= n once qOf r n >= 1), and it is unbounded (qOf_big: for
  every d there is N with d <= qOf r n for all n >= N); so the segregator with q = qOf r n applies at
  every large n and q grows without bound).

  th, qUp, qOf; th_mono, qUp_spec, qUp_ge, e_big, big_d, qOf_th, qOf_big.
    * th, qOf; qOf_th, qOf_big.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1276
import found.Pnp1114
import lib.Semi

namespace Found.Pnp1277

open Found.Pnp1276 (tw tw_le tw_ge)

/-- The tower threshold for parameter q. -/
def th (r q : Nat) : Nat := tw (3 * (2 * q * (r + 1)) + 3)

/-- The largest q <= k with th r q <= n, or 0. -/
def qUp (r n : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => match Nat.ble (th r (k + 1)) n with
    | true => k + 1
    | false => qUp r n k

def qOf (r n : Nat) : Nat := qUp r n n

theorem th_mono (r q q' : Nat) (h : q <= q') : th r q <= th r q' :=
  tw_le _ _ (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (r + 1) (Nat.mul_le_mul_left 2 h))) 3)

theorem qUp_spec (r n : Nat) : forall k, qUp r n k = 0 \/ th r (qUp r n k) <= n
  | 0 => Or.inl rfl
  | k + 1 => by
    show (match Nat.ble (th r (k + 1)) n with | true => k + 1 | false => qUp r n k) = 0 \/
      th r (match Nat.ble (th r (k + 1)) n with | true => k + 1 | false => qUp r n k) <= n
    cases hb : Nat.ble (th r (k + 1)) n with
    | true => exact Or.inr (Found.Pnp1114.ble_of _ _ hb)
    | false => exact qUp_spec r n k

theorem qUp_ge (r n j : Nat) (hj : th r j <= n) : forall k, j <= k -> j <= qUp r n k
  | 0, h => h
  | k + 1, h => by
    show j <= (match Nat.ble (th r (k + 1)) n with | true => k + 1 | false => qUp r n k)
    cases hb : Nat.ble (th r (k + 1)) n with
    | true => exact h
    | false =>
      cases Nat.lt_or_ge k j with
      | inl hl =>
        have e : j = k + 1 := Nat.le_antisymm h hl
        rw [e] at hj
        rw [Nat.ble_eq_true_of_le hj] at hb
        exact Bool.noConfusion hb
      | inr hg => exact qUp_ge r n j hj k hg

theorem e_big (d r : Nat) : 3 * (2 * d * (r + 1)) + 3 = (d + 2 * d * r) + (5 * d + 4 * d * r + 3) := by lib_nat

theorem big_d (r d : Nat) : d <= th r d := by
  refine Nat.le_trans ?_ (Nat.le_of_lt (tw_ge (3 * (2 * d * (r + 1)) + 3)))
  rw [e_big d r]
  exact Nat.le_trans (Nat.le_add_right d (2 * d * r)) (Nat.le_add_right _ _)

theorem qOf_th (r n : Nat) (h : 1 <= qOf r n) : th r (qOf r n) <= n := by
  cases qUp_spec r n n with
  | inl e => rw [qOf, e] at h; exact absurd h (Nat.not_succ_le_zero 0)
  | inr e => exact e

theorem qOf_big (r d : Nat) : Exists fun N => forall n, N <= n -> d <= qOf r n :=
  ⟨th r d, fun n hn => qUp_ge r n d hn n (Nat.le_trans (big_d r d) hn)⟩

end Found.Pnp1277

#print axioms Found.Pnp1277.th_mono
#print axioms Found.Pnp1277.qUp_spec
#print axioms Found.Pnp1277.qUp_ge
#print axioms Found.Pnp1277.e_big
#print axioms Found.Pnp1277.big_d
#print axioms Found.Pnp1277.qOf_th
#print axioms Found.Pnp1277.qOf_big
