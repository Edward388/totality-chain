/-
  ns/SerrinAgmon.lean — T37 cycle 185: the discrete L^∞ continuation criterion from sup Z and ∫‖Δu‖².

  Lean 4 core plus ns/SerrinRun, lib/OField, lib/RingTac. Over the prefix k < N of a run, with
      X_k⁴ ≤ C Z_k P_k   (Agmon),   A = h c² / (2ν),   S_N = A Σ_{k<N} X_k²,
  prefix Cauchy–Schwarz (by the Lagrange identity, no lists) gives (Σ X²)² ≤ N · C · M · Σ P when Z_k ≤ M, so
      A² · N · C · M · Σ_{k<N} P_k ≤ q²,  0 < q ≤ 1   ⇒   Z_N (1 − q) ≤ Z_0                     (serrin_agmon)
  and, choosing M with Z_0 ≤ M (1 − q), q < 1, the bound closes on itself:
      budget for every N  ⇒  Z_N ≤ M for every N                                            (continuation)
  Enstrophy stays bounded as long as N·Σ_{k<N}‖Δu_k‖² stays below q²/(A² C M): the R1-gap in discrete form.
-/
import ns.SerrinRun

namespace SerrinAgmon
open DetChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum YoungStep SerrinRun

variable {R : Type} (K : CRing R) (P : Pos K)

/-! ## Prefix sums -/

theorem sumA_succ (a : Nat → R) (n : Nat) : sumA K a (n + 1) = K.add (sumA K a n) (a n) := rfl

theorem sumA_ext (a b : Nat → R) (h : ∀ k, a k = b k) : ∀ n, sumA K a n = sumA K b n
  | 0 => rfl
  | n + 1 => by rw [sumA_succ, sumA_succ, sumA_ext a b h n, h n]

theorem sumA_mul (c : R) (a : Nat → R) : ∀ n, sumA K (fun k => K.mul c (a k)) n = K.mul c (sumA K a n)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | n + 1 => by rw [sumA_succ, sumA_succ, sumA_mul c a n]; lib_ring

theorem sumA_le (u v : Nat → R) : ∀ n, (∀ k, k < n → le K P (u k) (v k)) →
    le K P (sumA K u n) (sumA K v n)
  | 0, _ => le_refl K P _
  | n + 1, h => by
    rw [sumA_succ, sumA_succ]
    exact le_add2 K P (sumA_le u v n (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

/-! ## Prefix Cauchy–Schwarz by the Lagrange identity -/

def lagIn (x : Nat → R) (y : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (lagIn x y n) (K.mul (sub K (x n) y) (sub K (x n) y))

def lagD (x : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (lagD x n) (lagIn K x (x n) n)

theorem lagIn_eq (x : Nat → R) (y : R) : ∀ n,
    lagIn K x y n = K.add (sub K (sumA K (fun i => K.mul (x i) (x i)) n) (K.mul (K.add y y) (sumA K x n)))
      (K.mul (castN K n) (K.mul y y))
  | 0 => by
    show K.zero = K.add (sub K K.zero (K.mul (K.add y y) K.zero)) (K.mul K.zero (K.mul y y)); lib_ring
  | n + 1 => by
    have e : lagIn K x y (n + 1) = K.add (lagIn K x y n) (K.mul (sub K (x n) y) (sub K (x n) y)) := rfl
    have c : castN K (n + 1) = K.add K.one (castN K n) := rfl
    rw [e, lagIn_eq x y n, sumA_succ, sumA_succ, c]; lib_ring

theorem lagrange (x : Nat → R) : ∀ n,
    sub K (K.mul (castN K n) (sumA K (fun i => K.mul (x i) (x i)) n)) (K.mul (sumA K x n) (sumA K x n)) = lagD K x n
  | 0 => by show sub K (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.zero; lib_ring
  | n + 1 => by
    have e : lagD K x (n + 1) = K.add (lagD K x n) (lagIn K x (x n) n) := rfl
    have c : castN K (n + 1) = K.add K.one (castN K n) := rfl
    rw [e, ← lagrange x n, lagIn_eq, sumA_succ, sumA_succ, c]; lib_ring

theorem lagIn_nn (x : Nat → R) (y : R) : ∀ n, P.nn (lagIn K x y n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (lagIn_nn x y n) (P.nn_sq _)

theorem lagD_nn (x : Nat → R) : ∀ n, P.nn (lagD K x n)
  | 0 => P.nn_zero
  | n + 1 => P.nn_add _ _ (lagD_nn x n) (lagIn_nn K P x (x n) n)

/-- (Σ_{k<n} x_k)² ≤ n Σ_{k<n} x_k². -/
theorem cs_prefix (x : Nat → R) (n : Nat) :
    le K P (K.mul (sumA K x n) (sumA K x n)) (K.mul (castN K n) (sumA K (fun i => K.mul (x i) (x i)) n)) := by
  unfold le; rw [lagrange]; exact lagD_nn K P x n

/-- **Agmon over a prefix.** (Σ_{k<n} X_k²)² ≤ n · (C M) · Σ_{k<n} P_k. -/
theorem agmon_prefix (X Z Pp : Nat → R) (C M : R) (n : Nat) (hC : P.nn C) (hP : ∀ k, P.nn (Pp k))
    (hA : ∀ k, le K P (K.mul (K.mul (X k) (X k)) (K.mul (X k) (X k))) (K.mul C (K.mul (Z k) (Pp k))))
    (hZ : ∀ k, k < n → le K P (Z k) M) :
    le K P (K.mul (sumA K (fun k => K.mul (X k) (X k)) n) (sumA K (fun k => K.mul (X k) (X k)) n))
      (K.mul (castN K n) (K.mul (K.mul C M) (sumA K Pp n))) := by
  have cs := cs_prefix K P (fun k => K.mul (X k) (X k)) n
  have s1 := sumA_le K P _ _ n (fun k _ => hA k)
  have s2 := sumA_le K P (fun k => K.mul C (K.mul (Z k) (Pp k))) (fun k => K.mul (K.mul C M) (Pp k)) n
    (fun k hk => by
      have m := le_mul_left K P (P.nn_mul _ _ hC (hP k)) (hZ k hk)
      rw [show K.mul (K.mul C (Pp k)) (Z k) = K.mul C (K.mul (Z k) (Pp k)) by lib_ring,
          show K.mul (K.mul C (Pp k)) M = K.mul (K.mul C M) (Pp k) by lib_ring] at m
      exact m)
  rw [sumA_mul K (K.mul C M) Pp n] at s2
  exact le_trans K P cs (le_mul_left K P (nn_castN K P n) (le_trans K P s1 s2))

/-! ## Square roots without roots -/

theorem le_of_sq (F : OF K P) (S q : R) (hS : P.nn S) (hq : P.nn q) (hq0 : q ≠ K.zero)
    (h : le K P (K.mul S S) (K.mul q q)) : le K P S q := by
  have hqs : K.add q S ≠ K.zero := fun e => by
    have en : K.neg q = S := by
      rw [show K.neg q = K.add (K.add q S) (K.neg q) by rw [e]; lib_ring]; lib_ring
    exact hq0 (F.antisymm q hq (by rw [en]; exact hS))
  have hi := F.mul_inv _ hqs
  have e : K.mul (sub K (K.mul q q) (K.mul S S)) (F.inv (K.add q S))
      = K.mul (sub K q S) (K.mul (K.add q S) (F.inv (K.add q S))) := by lib_ring
  rw [hi] at e
  unfold le
  rw [show sub K q S = K.mul (sub K q S) K.one by lib_ring, ← e]
  exact P.nn_mul _ _ h (nn_inv K P F _ (P.nn_add _ _ hq hS) hqs)

/-! ## The criterion -/

def amp (F : OF K P) (h c ν : R) : R := K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul c c))

theorem sum_aRun (F : OF K P) (h c ν : R) (X : Nat → R) (n : Nat) :
    sumA K (aRun K P F h c ν X) n = K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) n) := by
  rw [← sumA_mul]
  exact sumA_ext K _ _ (fun k => by show K.mul _ _ = K.mul _ _; unfold amp; lib_ring) n

/-- **Discrete L^∞ continuation over a prefix.** -/
theorem serrin_agmon (F : OF K P) (Z r s X Pp : Nat → R) (h c ν C M q : R) (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (X k)) (r k)) (s k)) (K.mul ν (K.mul (s k) (s k)))))))
    (hC : P.nn C) (hP : ∀ k, P.nn (Pp k))
    (hA : ∀ k, le K P (K.mul (K.mul (X k) (X k)) (K.mul (X k) (X k))) (K.mul C (K.mul (Z k) (Pp k))))
    (N : Nat) (hZ : ∀ k, k < N → le K P (Z k) M)
    (hq : P.nn q) (hq0 : q ≠ K.zero) (hq1 : le K P q K.one)
    (budget : le K P (K.mul (K.mul (amp K P F h c ν) (amp K P F h c ν))
      (K.mul (castN K N) (K.mul (K.mul C M) (sumA K Pp N)))) (K.mul q q)) :
    le K P (K.mul (Z N) (sub K K.one q)) (Z 0) := by
  have hamp : P.nn (amp K P F h c ν) :=
    P.nn_mul _ _ (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0) (P.nn_mul _ _ hh (P.nn_sq c))
  have ha : ∀ k, P.nn (aRun K P F h c ν X k) := fun k =>
    P.nn_mul _ _ (nn_inv K P F _ (P.nn_add _ _ hν hν) hν0)
      (P.nn_mul _ _ hh (P.nn_mul _ _ (P.nn_sq c) (P.nn_sq (X k))))
  -- S² = A² T² ≤ A² · N C M ΣP ≤ q²
  have ag := le_mul_left K P (P.nn_sq (amp K P F h c ν)) (agmon_prefix K P X Z Pp C M N hC hP hA hZ)
  have sq : le K P (K.mul (sumA K (aRun K P F h c ν X) N) (sumA K (aRun K P F h c ν X) N)) (K.mul q q) := by
    rw [sum_aRun]
    rw [show K.mul (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N))
          (K.mul (amp K P F h c ν) (sumA K (fun k => K.mul (X k) (X k)) N))
        = K.mul (K.mul (amp K P F h c ν) (amp K P F h c ν))
          (K.mul (sumA K (fun k => K.mul (X k) (X k)) N) (sumA K (fun k => K.mul (X k) (X k)) N)) by lib_ring]
    exact le_trans K P ag budget
  have Sq := le_of_sq K P F _ q (sumA_nn K P _ ha N) hq hq0 sq
  -- 1 − S ≥ 1 − q ≥ 0
  have hS : P.nn (sub K K.one (sumA K (aRun K P F h c ν X) N)) := by
    have e : sub K K.one (sumA K (aRun K P F h c ν X) N)
        = K.add (sub K K.one q) (sub K q (sumA K (aRun K P F h c ν X) N)) := by lib_ring
    rw [e]; exact P.nn_add _ _ hq1 Sq
  have hZ0 : P.nn (Z 0) := by rw [← hr 0]; exact P.nn_sq _
  have run := serrin_run K P F Z r s X h c ν hh hν hν0 hr hZ0 step N hS
  have hZN : P.nn (Z N) := by rw [← hr N]; exact P.nn_sq _
  -- Z_N (1 − q) ≤ Z_N (1 − S)
  have m := le_mul_left K P hZN (show le K P (sub K K.one q) (sub K K.one (sumA K (aRun K P F h c ν X) N)) by
    unfold le
    rw [show sub K (sub K K.one (sumA K (aRun K P F h c ν X) N)) (sub K K.one q)
        = sub K q (sumA K (aRun K P F h c ν X) N) by lib_ring]
    exact Sq)
  exact le_trans K P m run

theorem lt_succ_cases {k n : Nat} (h : k < n + 1) : k < n ∨ k = n :=
  Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)

/-- **Continuation: the bound closes on itself.** -/
theorem continuation (F : OF K P) (Z r s X Pp : Nat → R) (h c ν C M q : R) (hh : P.nn h) (hν : P.nn ν)
    (hν0 : K.add ν ν ≠ K.zero) (hr : ∀ k, K.mul (r k) (r k) = Z k)
    (step : ∀ k, le K P (Z (k + 1))
      (K.add (Z k) (K.mul h (sub K (K.mul (K.mul (K.mul c (X k)) (r k)) (s k)) (K.mul ν (K.mul (s k) (s k)))))))
    (hC : P.nn C) (hP : ∀ k, P.nn (Pp k))
    (hA : ∀ k, le K P (K.mul (K.mul (X k) (X k)) (K.mul (X k) (X k))) (K.mul C (K.mul (Z k) (Pp k))))
    (hq : P.nn q) (hq0 : q ≠ K.zero) (hq1 : le K P q K.one) (hq1' : sub K K.one q ≠ K.zero)
    (hM : le K P (Z 0) (K.mul M (sub K K.one q)))
    (budget : ∀ N, le K P (K.mul (K.mul (amp K P F h c ν) (amp K P F h c ν))
      (K.mul (castN K N) (K.mul (K.mul C M) (sumA K Pp N)))) (K.mul q q)) :
    ∀ N, le K P (Z N) M := by
  have claim : ∀ N, ∀ k, k < N → le K P (Z k) M := by
    intro N
    induction N with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro k hk
      cases lt_succ_cases hk with
      | inl hl => exact ih k hl
      | inr he =>
        rw [he]
        have b := serrin_agmon K P F Z r s X Pp h c ν C M q hh hν hν0 hr step hC hP hA n ih hq hq0 hq1 (budget n)
        -- (M − Z_n)(1 − q) ≥ 0, then divide by 1 − q
        have t := le_trans K P b hM
        unfold le at t ⊢
        have hi := F.mul_inv _ hq1'
        have e : K.mul (sub K (K.mul M (sub K K.one q)) (K.mul (Z n) (sub K K.one q))) (F.inv (sub K K.one q))
            = K.mul (sub K M (Z n)) (K.mul (sub K K.one q) (F.inv (sub K K.one q))) := by lib_ring
        rw [hi] at e
        rw [show sub K M (Z n) = K.mul (sub K M (Z n)) K.one by lib_ring, ← e]
        exact P.nn_mul _ _ t (nn_inv K P F _ hq1 hq1')
  exact fun N => claim (N + 1) N (Nat.lt_succ_self N)

end SerrinAgmon

#print axioms SerrinAgmon.sumA_succ
#print axioms SerrinAgmon.sumA_ext
#print axioms SerrinAgmon.sumA_mul
#print axioms SerrinAgmon.sumA_le
#print axioms SerrinAgmon.lagIn_eq
#print axioms SerrinAgmon.lagrange
#print axioms SerrinAgmon.lagIn_nn
#print axioms SerrinAgmon.lagD_nn
#print axioms SerrinAgmon.cs_prefix
#print axioms SerrinAgmon.agmon_prefix
#print axioms SerrinAgmon.le_of_sq
#print axioms SerrinAgmon.sum_aRun
#print axioms SerrinAgmon.serrin_agmon
#print axioms SerrinAgmon.lt_succ_cases
#print axioms SerrinAgmon.continuation
