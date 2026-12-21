/-
  T330 piece 2291. found/Pnp2291 -- every polynomial is below a quasi-polynomial bound.

  n is below 2^(lg n + 1) (lt_lg, from the halving recursion: n < 2 hv n + 2, lt_hv). With Pnp310.pe_pow, a polynomial
  e at n is at most 2^(Ap e (lg n + 1) + Bp e), and Ap e L <= Ap e Ap e + L L (split at L <= Ap e), so pe e n is at
  most qpT 2 a n with a = 2^(Ap e Ap e + Bp e) (pe_qp). Hence NP_RM is inside the quasi-polynomial class without a
  hypothesis (np_nqp0).
    * hv_le, lt_hv, lt_lgF, lt_lg, mul_le_split, sq_eq, pe_qp, np_nqp0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2290
import found.Pnp310

namespace Found.Pnp2291

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp310 (Ap Bp pe_pow)
open Found.Pnp2290 (hv lgF lg qpT InNQPrm np_nqp)
open Found.Owf4 (InNPrm)

theorem hv_le : forall n : Nat, hv n <= n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => Nat.succ_le_succ (Nat.le_trans (hv_le n) (Nat.le_succ n))

theorem lt_hv : forall n : Nat, n < (hv n + 1) + (hv n + 1)
  | 0 => Nat.zero_lt_succ 1
  | 1 => Nat.lt_succ_self 1
  | n + 2 => by
    have ih := Nat.succ_lt_succ (Nat.succ_lt_succ (lt_hv n))
    show n + 2 < (hv n + 1 + 1) + (hv n + 1 + 1)
    rw [Nat.add_succ (hv n + 1 + 1) (hv n + 1), Nat.succ_add (hv n + 1) (hv n + 1)]
    exact ih

theorem lt_lgF : forall (k n : Nat), n <= k -> n < pow2 (lgF k n + 1)
  | 0, n, h => by
    cases h
    show 0 < 2
    exact Nat.zero_lt_succ 1
  | _ + 1, 0, _ => by
    show 0 < 2
    exact Nat.zero_lt_succ 1
  | _ + 1, 1, _ => by
    show 1 < 2
    exact Nat.lt_succ_self 1
  | k + 1, m + 2, h => by
    have hk : hv (m + 2) <= k := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (hv_le m))) h)
    have ih : hv (m + 2) + 1 <= pow2 (lgF k (hv (m + 2)) + 1) := lt_lgF k (hv (m + 2)) hk
    show m + 2 < pow2 (lgF k (hv (m + 2)) + 1) + pow2 (lgF k (hv (m + 2)) + 1)
    exact Nat.lt_of_lt_of_le (lt_hv (m + 2)) (Nat.add_le_add ih ih)

theorem lt_lg (n : Nat) : n < pow2 (lg n + 1) := lt_lgF n n (Nat.le_refl n)

theorem mul_le_split (A L : Nat) : A * L <= A * A + L * L := by
  cases Nat.lt_or_ge A L with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_right L (Nat.le_of_lt h)) (Nat.le_add_left _ _)
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_left A h) (Nat.le_add_right _ _)

theorem sq_eq (L : Nat) : L ^ 2 = L * L := by
  show 1 * L * L = L * L
  rw [Nat.one_mul]

/-- A polynomial is below the quasi-polynomial bound qpT 2 (2^(Ap e Ap e + Bp e)). -/
theorem pe_qp (e : PE) (n : Nat) : pe e n <= qpT 2 (pow2 (Ap e * Ap e + Bp e)) n := by
  have h1 : pe e n <= pe e (pow2 (lg n + 1)) := pe_mono n _ (Nat.le_of_lt (lt_lg n)) e
  have h2 := pe_pow (lg n + 1) e
  have h3 : Ap e * (lg n + 1) + Bp e <= (Ap e * Ap e + Bp e) + (lg n + 1) ^ 2 := by
    rw [sq_eq, Nat.add_right_comm]
    exact Nat.add_le_add_right (mul_le_split _ _) _
  have h4 := Found.Owf5.pow2_mono _ _ h3
  rw [Found.Owf5.pow2_add (Ap e * Ap e + Bp e) ((lg n + 1) ^ 2)] at h4
  show pe e n <= (pow2 (Ap e * Ap e + Bp e) + 1) * pow2 ((lg n + 1) ^ 2)
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h4
    (Nat.mul_le_mul_right _ (Nat.le_succ _))))

/-- NP_RM is inside the quasi-polynomial class. -/
theorem np_nqp0 (L : List Bool -> Bool) (h : InNPrm L) : InNQPrm L :=
  np_nqp (fun e => Exists.intro 2 (Exists.intro (pow2 (Ap e * Ap e + Bp e)) (pe_qp e))) L h

end Found.Pnp2291

#print axioms Found.Pnp2291.hv_le
#print axioms Found.Pnp2291.lt_hv
#print axioms Found.Pnp2291.lt_lgF
#print axioms Found.Pnp2291.lt_lg
#print axioms Found.Pnp2291.mul_le_split
#print axioms Found.Pnp2291.sq_eq
#print axioms Found.Pnp2291.pe_qp
#print axioms Found.Pnp2291.np_nqp0
