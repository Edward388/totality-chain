/-
  lib/Delannoy.lean — T46 shared library: Delannoy numbers D(m, n) = Σ_k C(m, k) C(n, k) 2^k (lattice paths with
  steps (1,0), (0,1), (1,1)) and their three-term recursion, over Nat, by hand.
    sumF, sum_shift, sum_add, sum_ext, sum_mul2   finite sums Σ_(k<N) f k (pointwise congruence without funext)
    dS, dS_stable          dS m n N = Σ_(k<N) C(m,k) C(n,k) 2^k is constant for N > n
    del, del_rec           D(m+1, n+1) = D(m, n+1) + D(m+1, n) + D(m, n)
    del_symm, del_zero     D(m, n) = D(n, m), D(0, n) = 1
    del_central            D(n, n) = 1, 3, 13, 63, 321 for n ≤ 4
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Binom
import lib.Semi

namespace LibDelannoy
open LibBinom

def sumF (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumF f N + f N

theorem sum_shift (f : Nat → Nat) : ∀ N, sumF f (N + 1) = f 0 + sumF (fun j => f (j + 1)) N
  | 0 => by show 0 + f 0 = f 0 + 0; lib_nat
  | N + 1 => by
    show sumF f (N + 1) + f (N + 1) = f 0 + (sumF (fun j => f (j + 1)) N + f (N + 1))
    rw [sum_shift f N]; lib_nat

theorem sum_add (f g : Nat → Nat) : ∀ N, sumF (fun k => f k + g k) N = sumF f N + sumF g N
  | 0 => rfl
  | N + 1 => by
    show sumF (fun k => f k + g k) N + (f N + g N) = (sumF f N + f N) + (sumF g N + g N)
    rw [sum_add f g N]; lib_nat

theorem sum_ext (f g : Nat → Nat) (h : ∀ k, f k = g k) : ∀ N, sumF f N = sumF g N
  | 0 => rfl
  | N + 1 => by
    show sumF f N + f N = sumF g N + g N
    rw [sum_ext f g h N, h N]

theorem sum_mul2 (f : Nat → Nat) : ∀ N, sumF (fun k => 2 * f k) N = 2 * sumF f N
  | 0 => rfl
  | N + 1 => by
    show sumF (fun k => 2 * f k) N + 2 * f N = 2 * (sumF f N + f N)
    rw [sum_mul2 f N]; lib_nat

/-- Σ_(k<N) C(m,k) C(n,k) 2^k. -/
def dS (m n N : Nat) : Nat := sumF (fun k => C m k * C n k * 2 ^ k) N

theorem C_big (n k : Nat) (h : n < k) : C n k = 0 := by
  match Nat.le.dest h with
  | ⟨j, hj⟩ =>
    have e : k = n + 1 + j := by rw [← hj]
    rw [e]; exact C_gt n j

theorem dS_stable1 (m n N : Nat) (h : n < N) : dS m n (N + 1) = dS m n N := by
  show dS m n N + C m N * C n N * 2 ^ N = dS m n N
  rw [C_big n N h]; lib_nat

/-- **Stability: the sum is constant once N > n.** -/
theorem dS_stable (m n : Nat) : ∀ j, dS m n (n + 1 + j) = dS m n (n + 1)
  | 0 => rfl
  | j + 1 => by
    rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by lib_nat, dS_stable1 m n _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _))]
    exact dS_stable m n j

/-- the core identity at a common length N + 1. -/
theorem dS_rec (m n N : Nat) (hN : n < N) :
    dS (m + 1) (n + 1) (N + 1) = dS m (n + 1) (N + 1) + dS (m + 1) n (N + 1) + dS m n (N + 1) := by
  unfold dS
  rw [sum_shift, sum_shift, sum_shift, sum_shift]
  have hL : sumF (fun j => C (m + 1) (j + 1) * C (n + 1) (j + 1) * 2 ^ (j + 1)) N
      = sumF (fun j => (C m j * C n j + C m j * C n (j + 1) + C m (j + 1) * C n j + C m (j + 1) * C n (j + 1)) * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    show (C m j + C m (j + 1)) * (C n j + C n (j + 1)) * 2 ^ (j + 1) = _
    generalize C m j = a; generalize C m (j + 1) = a'; generalize C n j = b; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  have h1 : sumF (fun j => C m (j + 1) * C (n + 1) (j + 1) * 2 ^ (j + 1)) N
      = sumF (fun j => (C m (j + 1) * C n j + C m (j + 1) * C n (j + 1)) * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    show C m (j + 1) * (C n j + C n (j + 1)) * 2 ^ (j + 1) = _
    generalize C m (j + 1) = a'; generalize C n j = b; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  have h2 : sumF (fun j => C (m + 1) (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N
      = sumF (fun j => (C m j * C n (j + 1) + C m (j + 1) * C n (j + 1)) * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    show (C m j + C m (j + 1)) * C n (j + 1) * 2 ^ (j + 1) = _
    generalize C m j = a; generalize C m (j + 1) = a'; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  -- the shifted diagonal sum: Σ_(j<N) C(m,j) C(n,j) 2^(j+1) = 2 dS m n N = 2 dS m n (N + 1)
  have hD : sumF (fun j => C m j * C n j * 2 ^ (j + 1)) N = 2 * (1 + sumF (fun j => C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N) := by
    have e0 : sumF (fun j => C m j * C n j * 2 ^ (j + 1)) N = sumF (fun j => 2 * (C m j * C n j * 2 ^ j)) N := by
      apply sum_ext; intro j
      show C m j * C n j * (2 ^ j * 2) = 2 * (C m j * C n j * 2 ^ j)
      generalize C m j * C n j = a; generalize 2 ^ j = t; lib_nat
    rw [e0, sum_mul2]
    have e1 := dS_stable1 m n N hN
    unfold dS at e1
    rw [← e1, sum_shift]
    show 2 * (C m 0 * C n 0 * 1 + _) = _
    rw [C_zero_right, C_zero_right]
  rw [hL, h1, h2]
  -- split all sums into monomial sums
  have sp4 := sum_add (fun j => (C m j * C n j + C m j * C n (j + 1) + C m (j + 1) * C n j) * 2 ^ (j + 1))
    (fun j => C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N
  have sp3 := sum_add (fun j => (C m j * C n j + C m j * C n (j + 1)) * 2 ^ (j + 1)) (fun j => C m (j + 1) * C n j * 2 ^ (j + 1)) N
  have sp2 := sum_add (fun j => C m j * C n j * 2 ^ (j + 1)) (fun j => C m j * C n (j + 1) * 2 ^ (j + 1)) N
  have spa := sum_add (fun j => C m (j + 1) * C n j * 2 ^ (j + 1)) (fun j => C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N
  have spb := sum_add (fun j => C m j * C n (j + 1) * 2 ^ (j + 1)) (fun j => C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N
  have eL : sumF (fun j => (C m j * C n j + C m j * C n (j + 1) + C m (j + 1) * C n j + C m (j + 1) * C n (j + 1)) * 2 ^ (j + 1)) N
      = sumF (fun j => (C m j * C n j + C m j * C n (j + 1) + C m (j + 1) * C n j) * 2 ^ (j + 1) + C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    generalize C m j = a; generalize C m (j + 1) = a'; generalize C n j = b; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  have eL3 : sumF (fun j => (C m j * C n j + C m j * C n (j + 1) + C m (j + 1) * C n j) * 2 ^ (j + 1)) N
      = sumF (fun j => (C m j * C n j + C m j * C n (j + 1)) * 2 ^ (j + 1) + C m (j + 1) * C n j * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    generalize C m j = a; generalize C m (j + 1) = a'; generalize C n j = b; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  have eL2 : sumF (fun j => (C m j * C n j + C m j * C n (j + 1)) * 2 ^ (j + 1)) N
      = sumF (fun j => C m j * C n j * 2 ^ (j + 1) + C m j * C n (j + 1) * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    generalize C m j = a; generalize C n j = b; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  have eA : sumF (fun j => (C m (j + 1) * C n j + C m (j + 1) * C n (j + 1)) * 2 ^ (j + 1)) N
      = sumF (fun j => C m (j + 1) * C n j * 2 ^ (j + 1) + C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    generalize C m (j + 1) = a'; generalize C n j = b; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  have eB : sumF (fun j => (C m j * C n (j + 1) + C m (j + 1) * C n (j + 1)) * 2 ^ (j + 1)) N
      = sumF (fun j => C m j * C n (j + 1) * 2 ^ (j + 1) + C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N := by
    apply sum_ext; intro j
    generalize C m j = a; generalize C m (j + 1) = a'; generalize C n (j + 1) = b'; generalize 2 ^ (j + 1) = t
    lib_nat
  rw [eL, sp4, eL3, sp3, eL2, sp2, eA, spa, eB, spb, hD]
  generalize sumF (fun j => C m (j + 1) * C n (j + 1) * 2 ^ (j + 1)) N = X
  generalize sumF (fun j => C m j * C n (j + 1) * 2 ^ (j + 1)) N = Y
  generalize sumF (fun j => C m (j + 1) * C n j * 2 ^ (j + 1)) N = Z
  rw [C_zero_right m, C_zero_right n, C_zero_right (m + 1), C_zero_right (n + 1)]
  show 1 * 1 * 1 + (2 * (1 + X) + Y + Z + X) = 1 * 1 * 1 + (Z + X) + (1 * 1 * 1 + (Y + X)) + (1 * 1 * 1 + X)
  lib_nat

/-- the Delannoy number D(m, n). -/
def del (m n : Nat) : Nat := dS m n (n + 1)

/-- **D(m+1, n+1) = D(m, n+1) + D(m+1, n) + D(m, n).** -/
theorem del_rec (m n : Nat) : del (m + 1) (n + 1) = del m (n + 1) + del (m + 1) n + del m n := by
  show dS (m + 1) (n + 1) (n + 1 + 1) = dS m (n + 1) (n + 1 + 1) + dS (m + 1) n (n + 1) + dS m n (n + 1)
  rw [dS_rec m n (n + 1) (Nat.lt_succ_self n)]
  rw [show dS (m + 1) n (n + 1 + 1) = dS (m + 1) n (n + 1) from dS_stable (m + 1) n 1,
    show dS m n (n + 1 + 1) = dS m n (n + 1) from dS_stable m n 1]

/-- **D(0, n) = 1.** -/
theorem del_zero (n : Nat) : del 0 n = 1 := by
  show dS 0 n (n + 1) = 1
  have : ∀ N, dS 0 n (N + 1) = 1 := by
    intro N; induction N with
    | zero => show 0 + C 0 0 * C n 0 * 2 ^ 0 = 1; rw [C_zero_right n]; rfl
    | succ N ih =>
      show dS 0 n (N + 1) + C 0 (N + 1) * C n (N + 1) * 2 ^ (N + 1) = 1
      rw [ih]; show 1 + 0 * C n (N + 1) * 2 ^ (N + 1) = 1; lib_nat
  exact this n

/-- **D(m, n) = D(n, m)** (the defining sum is symmetric once both lengths are large). -/
theorem del_symm (m n : Nat) : del m n = del n m := by
  have hsw : ∀ N, dS m n N = dS n m N := fun N => sum_ext _ _ (fun k => by
    show C m k * C n k * 2 ^ k = C n k * C m k * 2 ^ k
    generalize C m k = a; generalize C n k = b; lib_nat) N
  show dS m n (n + 1) = dS n m (m + 1)
  rw [← dS_stable m n m, hsw, show n + 1 + m = m + 1 + n by lib_nat, dS_stable n m n]

/-- **Central Delannoy numbers.** -/
theorem del_central : (List.range 5).map (fun n => del n n) = [1, 3, 13, 63, 321] := rfl

end LibDelannoy

#print axioms LibDelannoy.sum_shift
#print axioms LibDelannoy.sum_add
#print axioms LibDelannoy.sum_ext
#print axioms LibDelannoy.sum_mul2
#print axioms LibDelannoy.C_big
#print axioms LibDelannoy.dS_stable1
#print axioms LibDelannoy.dS_stable
#print axioms LibDelannoy.dS_rec
#print axioms LibDelannoy.del_rec
#print axioms LibDelannoy.del_zero
#print axioms LibDelannoy.del_symm
#print axioms LibDelannoy.del_central
