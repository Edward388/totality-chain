/-
  ym/HeatNat — T45, G44a4 (the Nat conditions of HeatClose.heat_m for all m, t): with N = 2m+t,
    A(m,t) = 64·9^{N+t}·8^N·(N+2)(m+1),  B(m,t,k) = k·7·25^{N+t}·5^N·(N+1)(m+2),
  A ≤ B holds for (t = 0, k = 3, m ≥ 1), (t = 1, k = 2, all m), (t ≥ 2, k = 1, all m).
  Induction in m (ratio ≤ 46656/62500) and in t (≤ 3240/12500). Lean 4 core only, no axioms.
-/
import ym.HeatClose

namespace HeatNat

def A (m t : Nat) : Nat := 64 * 3 ^ 0 * 9 ^ (2 * m + t + t) * (8 ^ (2 * m + t) * ((2 * m + t + 2) * (m + 1)))
def B (m t k : Nat) : Nat := k * (7 * 5 ^ 0 * 25 ^ (2 * m + t + t)) * (5 ^ (2 * m + t) * ((2 * m + t + 1) * (m + 2)))

theorem pw_add (a b : Nat) : ∀ c, a ^ (b + c) = a ^ b * a ^ c
  | 0 => by show a ^ b = a ^ b * 1; lib_nat
  | c + 1 => by
    show a ^ (b + c) * a = a ^ b * (a ^ c * a)
    rw [pw_add a b c]; lib_nat

theorem le_of_mul4 (x y : Nat) (h : 4 * x ≤ 4 * y) : x ≤ y := by
  cases Nat.lt_or_ge y x with
  | inl hlt =>
    have : 4 * y < 4 * x := Nat.mul_lt_mul_of_pos_left hlt (by decide)
    exact absurd (Nat.lt_of_lt_of_le this h) (Nat.lt_irrefl _)
  | inr hge => exact hge

set_option maxRecDepth 400000 in
/-- one step in m (m ≥ 1) -/
theorem step (m t k : Nat) (hm : 1 ≤ m) (h : A m t ≤ B m t k) : A (m + 1) t ≤ B (m + 1) t k := by
  unfold A B at *
  rw [show 2 * (m + 1) + t + t = (2 * m + t + t) + 2 by lib_nat, show 2 * (m + 1) + t = (2 * m + t) + 2 by lib_nat,
    pw_add 9 _ 2, pw_add 8 _ 2, pw_add 25 _ 2, pw_add 5 _ 2]
  generalize 9 ^ (2 * m + t + t) = X at *
  generalize 8 ^ (2 * m + t) = Y at *
  generalize 25 ^ (2 * m + t + t) = U at *
  generalize 5 ^ (2 * m + t) = V at *
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by cases m with | zero => exact absurd hm (by decide) | succ m => rfl⟩
  -- 4 (N+4)(m+2) ≤ 9 (N+2)(m+1)
  have p1 : 4 * ((2 * (m' + 1) + t + 2 + 2) * (m' + 1 + 1 + 1)) ≤ 9 * ((2 * (m' + 1) + t + 2) * (m' + 1 + 1)) := by
    rw [show 9 * ((2 * (m' + 1) + t + 2) * (m' + 1 + 1)) = 4 * ((2 * (m' + 1) + t + 2 + 2) * (m' + 1 + 1 + 1))
      + (10 * m' * m' + 5 * t * m' + 24 * m' + 6 * t) by lib_nat]
    exact Nat.le_add_right _ _
  have p2 : (2 * (m' + 1) + t + 1) * (m' + 1 + 2) ≤ (2 * (m' + 1) + t + 2 + 1) * (m' + 1 + 1 + 2) := by
    rw [show (2 * (m' + 1) + t + 2 + 1) * (m' + 1 + 1 + 2) = (2 * (m' + 1) + t + 1) * (m' + 1 + 2)
      + (2 * m' + t + 2 * (m' + 3) + 3 + 2) by lib_nat]
    exact Nat.le_add_right _ _
  have hc : 9 * (9 ^ 2 * 8 ^ 2) ≤ 4 * (25 ^ 2 * 5 ^ 2) := by decide
  generalize 3 ^ 0 = e3 at *
  generalize 9 ^ 2 = a at *
  generalize 8 ^ 2 = b at *
  generalize 25 ^ 2 = u at *
  generalize 5 ^ 2 = v at *
  apply le_of_mul4
  calc 4 * (64 * e3 * (X * a) * (Y * b * ((2 * (m' + 1) + t + 2 + 2) * (m' + 1 + 1 + 1))))
      = a * b * (64 * e3 * X * Y) * (4 * ((2 * (m' + 1) + t + 2 + 2) * (m' + 1 + 1 + 1))) := by lib_nat
    _ ≤ a * b * (64 * e3 * X * Y) * (9 * ((2 * (m' + 1) + t + 2) * (m' + 1 + 1))) := Nat.mul_le_mul_left _ p1
    _ = (9 * (a * b)) * (64 * e3 * X * (Y * ((2 * (m' + 1) + t + 2) * (m' + 1 + 1)))) := by lib_nat
    _ ≤ (9 * (a * b)) * (k * (7 * e3 * U) * (V * ((2 * (m' + 1) + t + 1) * (m' + 1 + 2)))) := Nat.mul_le_mul_left _ h
    _ ≤ (4 * (u * v)) * (k * (7 * e3 * U) * (V * ((2 * (m' + 1) + t + 1) * (m' + 1 + 2)))) := Nat.mul_le_mul_right _ hc
    _ = 4 * (u * v * (k * 7 * e3 * U * V) * ((2 * (m' + 1) + t + 1) * (m' + 1 + 2))) := by lib_nat
    _ ≤ 4 * (u * v * (k * 7 * e3 * U * V) * ((2 * (m' + 1) + t + 2 + 1) * (m' + 1 + 1 + 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p2)
    _ = 4 * (k * (7 * e3 * (U * u)) * (V * v * ((2 * (m' + 1) + t + 2 + 1) * (m' + 1 + 1 + 2)))) := by lib_nat

set_option maxRecDepth 400000 in
/-- the step m = 0 → 1 for t ≥ 2 -/
theorem step0 (t k : Nat) (ht : 2 ≤ t) (h : A 0 t ≤ B 0 t k) : A 1 t ≤ B 1 t k := by
  unfold A B at *
  rw [show 2 * 1 + t + t = (2 * 0 + t + t) + 2 by lib_nat, show 2 * 1 + t = (2 * 0 + t) + 2 by lib_nat,
    pw_add 9 _ 2, pw_add 8 _ 2, pw_add 25 _ 2, pw_add 5 _ 2]
  generalize 9 ^ (2 * 0 + t + t) = X at *
  generalize 8 ^ (2 * 0 + t) = Y at *
  generalize 25 ^ (2 * 0 + t + t) = U at *
  generalize 5 ^ (2 * 0 + t) = V at *
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by
    cases t with
    | zero => exact absurd ht (by decide)
    | succ t => cases t with
      | zero => exact absurd ht (by decide)
      | succ t => rfl⟩
  have p1 : (2 * 0 + (t' + 2) + 2 + 2) * (1 + 1) ≤ 3 * ((2 * 0 + (t' + 2) + 2) * (0 + 1)) := by
    rw [show 3 * ((2 * 0 + (t' + 2) + 2) * (0 + 1)) = (2 * 0 + (t' + 2) + 2 + 2) * (1 + 1) + t' by lib_nat]
    exact Nat.le_add_right _ _
  have p2 : (2 * 0 + (t' + 2) + 1) * (0 + 2) ≤ (2 * 0 + (t' + 2) + 2 + 1) * (1 + 2) := by
    rw [show (2 * 0 + (t' + 2) + 2 + 1) * (1 + 2) = (2 * 0 + (t' + 2) + 1) * (0 + 2) + (t' + 9) by lib_nat]
    exact Nat.le_add_right _ _
  have hc : 9 ^ 2 * 8 ^ 2 * 3 ≤ 25 ^ 2 * 5 ^ 2 := by decide
  generalize 3 ^ 0 = e3 at *
  generalize 9 ^ 2 = a at *
  generalize 8 ^ 2 = b at *
  generalize 25 ^ 2 = u at *
  generalize 5 ^ 2 = v at *
  calc 64 * e3 * (X * a) * (Y * b * ((2 * 0 + (t' + 2) + 2 + 2) * (1 + 1)))
      = a * b * (64 * e3 * X * Y) * ((2 * 0 + (t' + 2) + 2 + 2) * (1 + 1)) := by lib_nat
    _ ≤ a * b * (64 * e3 * X * Y) * (3 * ((2 * 0 + (t' + 2) + 2) * (0 + 1))) := Nat.mul_le_mul_left _ p1
    _ = (a * b * 3) * (64 * e3 * X * (Y * ((2 * 0 + (t' + 2) + 2) * (0 + 1)))) := by lib_nat
    _ ≤ (a * b * 3) * (k * (7 * e3 * U) * (V * ((2 * 0 + (t' + 2) + 1) * (0 + 2)))) := Nat.mul_le_mul_left _ h
    _ ≤ (u * v) * (k * (7 * e3 * U) * (V * ((2 * 0 + (t' + 2) + 1) * (0 + 2)))) := Nat.mul_le_mul_right _ hc
    _ = u * v * (k * 7 * e3 * U * V) * ((2 * 0 + (t' + 2) + 1) * (0 + 2)) := by lib_nat
    _ ≤ u * v * (k * 7 * e3 * U * V) * ((2 * 0 + (t' + 2) + 2 + 1) * (1 + 2)) := Nat.mul_le_mul_left _ p2
    _ = k * (7 * e3 * (U * u)) * (V * v * ((2 * 0 + (t' + 2) + 2 + 1) * (1 + 2))) := by lib_nat

set_option maxRecDepth 400000 in
/-- the step in t at m = 0, k = 1 (t ≥ 2) -/
theorem tstep (t : Nat) (ht : 2 ≤ t) (h : A 0 t ≤ B 0 t 1) : A 0 (t + 1) ≤ B 0 (t + 1) 1 := by
  unfold A B at *
  rw [show 2 * 0 + (t + 1) + (t + 1) = (2 * 0 + t + t) + 2 by lib_nat, show 2 * 0 + (t + 1) = (2 * 0 + t) + 1 by lib_nat,
    pw_add 9 _ 2, pw_add 8 _ 1, pw_add 25 _ 2, pw_add 5 _ 1]
  generalize 9 ^ (2 * 0 + t + t) = X at *
  generalize 8 ^ (2 * 0 + t) = Y at *
  generalize 25 ^ (2 * 0 + t + t) = U at *
  generalize 5 ^ (2 * 0 + t) = V at *
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by
    cases t with
    | zero => exact absurd ht (by decide)
    | succ t => cases t with
      | zero => exact absurd ht (by decide)
      | succ t => rfl⟩
  have p1 : 4 * ((2 * 0 + (t' + 2) + 1 + 2) * (0 + 1)) ≤ 5 * ((2 * 0 + (t' + 2) + 2) * (0 + 1)) := by
    rw [show 5 * ((2 * 0 + (t' + 2) + 2) * (0 + 1)) = 4 * ((2 * 0 + (t' + 2) + 1 + 2) * (0 + 1)) + t' by lib_nat]
    exact Nat.le_add_right _ _
  have p2 : (2 * 0 + (t' + 2) + 1) * (0 + 2) ≤ (2 * 0 + (t' + 2) + 1 + 1) * (0 + 2) := by
    rw [show (2 * 0 + (t' + 2) + 1 + 1) * (0 + 2) = (2 * 0 + (t' + 2) + 1) * (0 + 2) + 2 by lib_nat]
    exact Nat.le_add_right _ _
  have hc : 9 ^ 2 * 8 ^ 1 * 5 ≤ 4 * (25 ^ 2 * 5 ^ 1) := by decide
  generalize 3 ^ 0 = e3 at *
  generalize 9 ^ 2 = a at *
  generalize 8 ^ 1 = b at *
  generalize 25 ^ 2 = u at *
  generalize 5 ^ 1 = v at *
  apply le_of_mul4
  calc 4 * (64 * e3 * (X * a) * (Y * b * ((2 * 0 + (t' + 2) + 1 + 2) * (0 + 1))))
      = a * b * (64 * e3 * X * Y) * (4 * ((2 * 0 + (t' + 2) + 1 + 2) * (0 + 1))) := by lib_nat
    _ ≤ a * b * (64 * e3 * X * Y) * (5 * ((2 * 0 + (t' + 2) + 2) * (0 + 1))) := Nat.mul_le_mul_left _ p1
    _ = (a * b * 5) * (64 * e3 * X * (Y * ((2 * 0 + (t' + 2) + 2) * (0 + 1)))) := by lib_nat
    _ ≤ (a * b * 5) * (1 * (7 * e3 * U) * (V * ((2 * 0 + (t' + 2) + 1) * (0 + 2)))) := Nat.mul_le_mul_left _ h
    _ ≤ (4 * (u * v)) * (1 * (7 * e3 * U) * (V * ((2 * 0 + (t' + 2) + 1) * (0 + 2)))) := Nat.mul_le_mul_right _ hc
    _ = 4 * (u * v * (7 * e3 * U * V) * ((2 * 0 + (t' + 2) + 1) * (0 + 2))) := by lib_nat
    _ ≤ 4 * (u * v * (7 * e3 * U * V) * ((2 * 0 + (t' + 2) + 1 + 1) * (0 + 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ p2)
    _ = 4 * (1 * (7 * e3 * (U * u)) * (V * v * ((2 * 0 + (t' + 2) + 1 + 1) * (0 + 2)))) := by lib_nat

theorem base10 : A 1 0 ≤ B 1 0 3 := by unfold A B; decide
theorem base01 : A 0 1 ≤ B 0 1 2 := by unfold A B; decide
theorem base11 : A 1 1 ≤ B 1 1 2 := by unfold A B; decide
theorem base02 : A 0 2 ≤ B 0 2 1 := by unfold A B; decide

/-- t = 0, k = 3, m ≥ 1 -/
theorem fam0 : ∀ m, A (m + 1) 0 ≤ B (m + 1) 0 3
  | 0 => base10
  | m + 1 => step (m + 1) 0 3 (Nat.succ_le_succ (Nat.zero_le m)) (fam0 m)

/-- t = 1, k = 2, all m -/
theorem fam1 : ∀ m, A m 1 ≤ B m 1 2
  | 0 => base01
  | 1 => base11
  | m + 2 => step (m + 1) 1 2 (Nat.succ_le_succ (Nat.zero_le m)) (fam1 (m + 1))

theorem g0 : ∀ t', A 0 (t' + 2) ≤ B 0 (t' + 2) 1
  | 0 => base02
  | t' + 1 => tstep (t' + 2) (Nat.le_add_left 2 t') (g0 t')

/-- t ≥ 2, k = 1, all m -/
theorem fam2 (t' : Nat) : ∀ m, A m (t' + 2) ≤ B m (t' + 2) 1
  | 0 => g0 t'
  | 1 => step0 (t' + 2) 1 (Nat.le_add_left 2 t') (g0 t')
  | m + 2 => step (m + 1) (t' + 2) 1 (Nat.succ_le_succ (Nat.zero_le m)) (fam2 t' (m + 1))

end HeatNat

#print axioms HeatNat.pw_add
#print axioms HeatNat.le_of_mul4
#print axioms HeatNat.step
#print axioms HeatNat.step0
#print axioms HeatNat.tstep
#print axioms HeatNat.base10
#print axioms HeatNat.base01
#print axioms HeatNat.base11
#print axioms HeatNat.base02
#print axioms HeatNat.fam0
#print axioms HeatNat.fam1
#print axioms HeatNat.g0
#print axioms HeatNat.fam2
