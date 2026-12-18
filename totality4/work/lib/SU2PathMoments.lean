/-
  lib/SU2PathMoments.lean — T46 shared library: dimension and Casimir sums of chi_i ⊗ chi_1^(⊗b), via the half-line walks
  Pw(b, i, c) of lib/SU2PathCK (the multiplicity of chi_c in chi_i chi_1^b).
    transferF    F(R) = F(R+1) = 0  ->  Σ_(n≤R) w(n) gs F (n) = Σ_(n≤R) gs w (n) F(n)
    Pw1          Pw(b, 1, c) = Bf(b + 1, c)
    dim_path     i + b < R  ->  Σ_(c≤R) (c+1) Pw(b, i, c) = (i + 1) 2^b
    cas_path     i + b < R  ->  Σ_(c≤R) c(c+1)(c+2) Pw(b, i, c) = 2^b (i(i+1)(i+2) + 3 b (i + 1))
    path_mom_check   spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2PathSym
import lib.SU2BfMoments

namespace LibSU2PathMoments
open LibSatoTateExp (Bf)
open LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2BfMoments

/-- **Transfer for any sequence vanishing at R and R + 1.** -/
theorem transferF (w F : Nat → Nat) (R : Nat) (h1 : F R = 0) (h2 : F (R + 1) = 0) :
    sN (fun n => w n * gs F n) (R + 1) = sN (fun n => gs w n * F n) (R + 1) := by
  rw [sN_congr (fun n => gs w n * F n) (fun n => F n * gs w n) (fun n => Nat.mul_comm _ _) (R + 1), edge, edge]
  show sN (fun n => w n * F (n + 1)) R + w R * F (R + 1) + sN (fun n => w (n + 1) * F n) R
    = sN (fun n => F n * w (n + 1)) R + F R * w (R + 1) + sN (fun n => F (n + 1) * w n) R
  rw [h1, h2, sN_congr (fun n => F n * w (n + 1)) (fun n => w (n + 1) * F n) (fun n => Nat.mul_comm _ _) R,
    sN_congr (fun n => F (n + 1) * w n) (fun n => w n * F (n + 1)) (fun n => Nat.mul_comm _ _) R]
  generalize sN (fun n => w n * F (n + 1)) R = x; generalize sN (fun n => w (n + 1) * F n) R = y
  show x + w R * 0 + y = y + 0 * w (R + 1) + x
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_comm]

/-- **Pw(b, 1, c) = Bf(b + 1, c).** -/
theorem Pw1 (b c : Nat) : Pw b 1 c = Bf (b + 1) c := by
  rw [← Pw_Bf, first_step]; rfl

theorem step_sum (w : Nat → Nat) (b i R : Nat) (h : i + b + 1 < R) :
    sN (fun c => w c * Pw (b + 1) i c) (R + 1) = sN (fun c => gs w c * Pw b i c) (R + 1) := by
  show sN (fun c => w c * gs (Pw b i) c) (R + 1) = _
  exact transferF w (Pw b i) R (Pw_far b i R (Nat.lt_of_succ_lt h))
    (Pw_far b i (R + 1) (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt h)))

theorem base_sum (w : Nat → Nat) (i R : Nat) (h : i ≤ R) : sN (fun c => w c * Pw 0 i c) (R + 1) = w i := by
  rw [sN_congr _ (fun c => w c * dl c i) (fun c => by show w c * dl i c = _; rw [dl_symm]) (R + 1)]
  exact (sum_delta w i R).1 h

/-- **Σ_(c≤R) (c+1) Pw(b, i, c) = (i + 1) 2^b for i + b < R.** -/
theorem dim_path (i R : Nat) : ∀ b, i + b < R → sN (fun c => (c + 1) * Pw b i c) (R + 1) = (i + 1) * 2 ^ b
  | 0, h => by rw [base_sum _ i R (Nat.le_of_lt h)]; show i + 1 = (i + 1) * 1; rw [Nat.mul_one]
  | b + 1, h => by
    rw [step_sum (fun c => c + 1) b i R h,
      sN_congr _ (fun c => 2 * ((c + 1) * Pw b i c)) (fun c => by rw [lin_gs]; generalize Pw b i c = x; lib_nat) (R + 1),
      sN_mul_left, dim_path i R b (Nat.lt_of_succ_lt h)]
    show _ = (i + 1) * (2 ^ b * 2)
    generalize 2 ^ b = p; lib_nat

/-- **Σ_(c≤R) c(c+1)(c+2) Pw(b, i, c) = 2^b (i(i+1)(i+2) + 3 b (i + 1)) for i + b < R.** -/
theorem cas_path (i R : Nat) : ∀ b, i + b < R → sN (fun c => cub c * Pw b i c) (R + 1) = 2 ^ b * (cub i + 3 * b * (i + 1))
  | 0, h => by
    rw [base_sum _ i R (Nat.le_of_lt h)]
    show cub i = 1 * (cub i + 3 * 0 * (i + 1))
    generalize cub i = x; lib_nat
  | b + 1, h => by
    rw [step_sum cub b i R h,
      sN_congr _ (fun c => 2 * (cub c * Pw b i c) + 6 * ((c + 1) * Pw b i c)) (fun c => by
        rw [cub_gs]; generalize cub c = x; generalize Pw b i c = y; lib_nat) (R + 1),
      sN_add, sN_mul_left, sN_mul_left, cas_path i R b (Nat.lt_of_succ_lt h), dim_path i R b (Nat.lt_of_succ_lt h)]
    show _ = 2 ^ b * 2 * (cub i + 3 * (b + 1) * (i + 1))
    generalize 2 ^ b = p; generalize cub i = x
    lib_nat

/-- **Spot checks: chi_2 chi_1^3 has dimension 24 and Casimir sum 8 (24 + 27) = 408.** -/
theorem path_mom_check : sN (fun c => (c + 1) * Pw 3 2 c) 7 = 24 ∧ sN (fun c => cub c * Pw 3 2 c) 7 = 408 ∧
    Pw 4 1 3 = Bf 5 3 := by decide

end LibSU2PathMoments

#print axioms LibSU2PathMoments.transferF
#print axioms LibSU2PathMoments.Pw1
#print axioms LibSU2PathMoments.step_sum
#print axioms LibSU2PathMoments.base_sum
#print axioms LibSU2PathMoments.dim_path
#print axioms LibSU2PathMoments.cas_path
#print axioms LibSU2PathMoments.path_mom_check
