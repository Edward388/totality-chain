/-
  lib/SU2WalkProps.lean — T46 shared library: properties of the walk counts W_k(m, n) on the path graph {0, ..., k}
  (lib/SU2Walks).
    remQ, rem_form      for every t (no level relation): t^m = Σ_(n ≤ k) W_k(m,n) chi_n(t) + chi_(k+1)(t) Q_m(t),
                        Q_0 = 0, Q_(m+1) = t Q_m + W_k(m,k)
    mask_zero           mask k n 0 = 0
    W_support           m < n -> W_k(m,n) = 0
    W_parity            m + n = 2r + 1 -> W_k(m,n) = 0
    W_stable            m ≤ k -> W_k(m,n) = W_(k+1)(m,n)        (short walks do not see the top)
    ballot, ballot_rec  B(m,n) = W_m(m,n);  B(m+1, n+1) = B(m,n) + B(m,n+2),  B(m+1, 0) = B(m,1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2Walks

namespace LibSU2WalkProps
open DetChain LibRing LibSU2Char LibSU2SMatrix LibSU2Walks

section
variable {R : Type} (K : CRing R) (t : R)

/-- the quotient Q_m(t) of t^m by chi_(k+1)(t). -/
def remQ (k : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (K.mul t (remQ k m)) (castN K (W k m k))

/-- **t^m = Σ_(n ≤ k) W_k(m,n) chi_n(t) + chi_(k+1)(t) Q_m(t), for every t.** -/
theorem rem_form (k : Nat) : ∀ m,
    pw K t m = K.add (sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1)) (K.mul (chi K t K.one (k + 1)) (remQ K t k m))
  | 0 => by
    rw [base_sum K t k k]; show K.one = K.add K.one (K.mul (chi K t K.one (k + 1)) K.zero)
    generalize chi K t K.one (k + 1) = c; lib_ring
  | m + 1 => by
    show K.mul (pw K t m) t = K.add _ (K.mul (chi K t K.one (k + 1)) (K.add (K.mul t (remQ K t k m)) (castN K (W k m k))))
    rw [rem_form k m]
    have s := shift_sum K t (fun n => castN K (W k m n)) k
    rw [W_top k m (k + 1) (Nat.lt_succ_self k)] at s
    have e : K.mul (K.add (sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1)) (K.mul (chi K t K.one (k + 1)) (remQ K t k m))) t
        = K.add (K.mul t (sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1))) (K.mul (K.mul (chi K t K.one (k + 1)) (remQ K t k m)) t) := by
      generalize sS K (fun n => K.mul (castN K (W k m n)) (chi K t K.one n)) (k + 1) = S
      generalize chi K t K.one (k + 1) = c; generalize remQ K t k m = Q; lib_ring
    rw [e, s, sS_congr_lt K _ (fun n => K.mul (castN K (W k (m + 1) n)) (chi K t K.one n)) (k + 1)
      (fun j hj => by rw [wp_W K k m j hj])]
    generalize sS K (fun n => K.mul (castN K (W k (m + 1) n)) (chi K t K.one n)) (k + 1) = S
    generalize castN K (W k m k) = a; generalize chi K t K.one k = c; generalize chi K t K.one (k + 1) = c1
    generalize remQ K t k m = Q
    show K.add (K.add (K.add S (K.mul a c1)) (K.neg (K.mul K.zero c))) (K.mul (K.mul c1 Q) t) = K.add S (K.mul c1 (K.add (K.mul t Q) a))
    lib_ring

end

theorem mask_zero (k n : Nat) : mask k n 0 = 0 := by
  show (match Nat.ble n k with | true => 0 | false => 0) = 0
  generalize Nat.ble n k = b
  cases b <;> rfl

/-- **Support: m < n implies W_k(m,n) = 0.** -/
theorem W_support (k : Nat) : ∀ m n, m < n → W k m n = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n + 1, h => by
    have h' : m < n := Nat.lt_of_succ_lt_succ h
    show mask k (n + 1) (W k m n + W k m (n + 2)) = 0
    rw [W_support k m n h', W_support k m (n + 2) (Nat.lt_trans h' (Nat.lt_succ_of_lt (Nat.lt_succ_self n)))]
    exact mask_zero k (n + 1)

/-- **Parity: m + n odd implies W_k(m,n) = 0.** -/
theorem W_parity (k : Nat) : ∀ m n r, m + n = 2 * r + 1 → W k m n = 0
  | 0, 0, r, h => Nat.noConfusion (show Nat.succ (2 * r) = Nat.zero from h.symm)
  | 0, _ + 1, _, _ => rfl
  | m + 1, 0, r, h => W_parity k m 1 r (by rw [← h])
  | m + 1, n + 1, r, h => by
    match r with
    | 0 =>
      have e : m + n + 2 = 1 := by rw [show m + n + 2 = m + 1 + (n + 1) by lib_nat]; exact h
      exact Nat.noConfusion (Nat.succ.inj e)
    | r + 1 =>
      show mask k (n + 1) (W k m n + W k m (n + 2)) = 0
      have e2 : m + n + 2 = 2 * r + 1 + 2 := by rw [show m + n + 2 = m + 1 + (n + 1) by lib_nat, h]; lib_nat
      have e1 : m + n = 2 * r + 1 := Nat.succ.inj (Nat.succ.inj e2)
      rw [W_parity k m n r e1, W_parity k m (n + 2) (r + 1) (by rw [show m + (n + 2) = m + n + 2 by lib_nat, e1]; lib_nat)]
      exact mask_zero k (n + 1)

/-- **Stability: m ≤ k implies W_k(m,n) = W_(k+1)(m,n).** -/
theorem W_stable (k : Nat) : ∀ m, m ≤ k → ∀ n, W k m n = W (k + 1) m n
  | 0, _, _ => rfl
  | m + 1, hm, 0 => W_stable k m (Nat.le_of_succ_le hm) 1
  | m + 1, hm, n + 1 => by
    have ih := W_stable k m (Nat.le_of_succ_le hm)
    match Nat.lt_or_ge k (n + 1) with
    | Or.inl hlt =>
      rw [W_top k (m + 1) (n + 1) hlt]
      show 0 = mask (k + 1) (n + 1) (W (k + 1) m n + W (k + 1) m (n + 2))
      have h1 : m < n := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hm) (Nat.le_of_lt_succ hlt)
      rw [W_support (k + 1) m n h1, W_support (k + 1) m (n + 2) (Nat.lt_trans h1 (Nat.lt_succ_of_lt (Nat.lt_succ_self n))), mask_zero]
    | Or.inr hge =>
      rw [W_succ k m n hge, W_succ (k + 1) m n (Nat.le_succ_of_le hge), ih n, ih (n + 2)]

/-- untruncated ballot numbers: walks of length m from 0 to n on the half-line. -/
def ballot (m n : Nat) : Nat := W m m n

theorem ballot_W (m : Nat) : ∀ j n, W (m + j) m n = ballot m n
  | 0, _ => rfl
  | j + 1, n => by show W (m + j + 1) m n = _; rw [← W_stable (m + j) m (Nat.le_add_right m j) n]; exact ballot_W m j n

/-- **B(m+1, n+1) = B(m, n) + B(m, n+2) and B(m+1, 0) = B(m, 1).** -/
theorem ballot_rec (m n : Nat) : ballot (m + 1) (n + 1) = ballot m n + ballot m (n + 2) ∧ ballot (m + 1) 0 = ballot m 1 := by
  refine ⟨?_, ?_⟩
  · show W (m + 1) (m + 1) (n + 1) = _
    match Nat.lt_or_ge (m + 1) (n + 1) with
    | Or.inl hlt =>
      have h1 : m < n := Nat.lt_of_succ_lt_succ hlt
      rw [W_support (m + 1) (m + 1) (n + 1) hlt]
      show 0 = W m m n + W m m (n + 2)
      rw [W_support m m n h1, W_support m m (n + 2) (Nat.lt_trans h1 (Nat.lt_succ_of_lt (Nat.lt_succ_self n)))]
    | Or.inr hge =>
      rw [W_succ (m + 1) m n hge, ballot_W m 1 n, ballot_W m 1 (n + 2)]
  · show W (m + 1) m 1 = W m m 1
    exact ballot_W m 1 1

end LibSU2WalkProps

#print axioms LibSU2WalkProps.rem_form
#print axioms LibSU2WalkProps.mask_zero
#print axioms LibSU2WalkProps.W_support
#print axioms LibSU2WalkProps.W_parity
#print axioms LibSU2WalkProps.W_stable
#print axioms LibSU2WalkProps.ballot_W
#print axioms LibSU2WalkProps.ballot_rec
