/-
  lib/SU2BfMoments.lean — T46 shared library: weighted sums of the SU(2) multiplicities Bf(m, n) (lib/SatoTateExp),
  i.e. the values at t = 2 of t^m and of its derivative, by moving one step of the walk onto the weight.
    transfer     m + 1 ≤ R  ->  Σ_(n≤R) w(n) Bf(m + 1, n) = Σ_(n≤R) (w(n − 1) + w(n + 1)) Bf(m, n)     (w(−1) = 0)
    dim_sum      m ≤ R  ->  Σ_(n≤R) (n + 1) Bf(m, n) = 2^m                       (dimension of (C^2)^(⊗m))
    cub_gs       w(n) = n(n+1)(n+2):  w(n − 1) + w(n + 1) = 2 w(n) + 6(n + 1)
    cas_sum      m ≤ R  ->  Σ_(n≤R) n(n+1)(n+2) Bf(m, n) = 3 m 2^m              (t^m differentiated at t = 2)
    mom_check    spot checks at m = 5
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2BfConv

namespace LibSU2BfMoments
open LibSatoTateExp (Bf)
open LibSU2WalkImages LibSU2BfConv

/-- **Transfer: Σ w(n) Bf(m + 1, n) = Σ gs w (n) Bf(m, n) for m + 1 ≤ R.** -/
theorem transfer (w : Nat → Nat) (m R : Nat) (hR : m + 1 ≤ R) :
    sN (fun n => w n * Bf (m + 1) n) (R + 1) = sN (fun n => gs w n * Bf m n) (R + 1) := by
  rw [sN_congr _ (fun n => w n * gs (Bf m) n) (fun n => by rw [gs_Bf]) (R + 1),
    sN_congr (fun n => gs w n * Bf m n) (fun n => Bf m n * gs w n) (fun n => Nat.mul_comm _ _) (R + 1),
    edge, edge]
  have t1 : Bf m (R + 1) = 0 := LibSU2WalkReflect.Bf_far m (R + 1) (Nat.lt_succ_of_lt hR)
  have t2 : Bf m R = 0 := LibSU2WalkReflect.Bf_far m R hR
  show sN (fun n => w n * Bf m (n + 1)) R + w R * Bf m (R + 1) + sN (fun n => w (n + 1) * Bf m n) R
    = sN (fun n => Bf m n * w (n + 1)) R + Bf m R * w (R + 1) + sN (fun n => Bf m (n + 1) * w n) R
  rw [t1, t2, sN_congr (fun n => Bf m n * w (n + 1)) (fun n => w (n + 1) * Bf m n) (fun n => Nat.mul_comm _ _) R,
    sN_congr (fun n => Bf m (n + 1) * w n) (fun n => w n * Bf m (n + 1)) (fun n => Nat.mul_comm _ _) R]
  generalize sN (fun n => w n * Bf m (n + 1)) R = x; generalize sN (fun n => w (n + 1) * Bf m n) R = y
  show x + w R * 0 + y = y + 0 * w (R + 1) + x
  rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero, Nat.add_comm]

theorem sN_mul_left (c : Nat) (f : Nat → Nat) : ∀ R, sN (fun n => c * f n) R = c * sN f R
  | 0 => rfl
  | R + 1 => by
    show sN (fun n => c * f n) R + c * f R = c * (sN f R + f R)
    rw [sN_mul_left c f R, Nat.mul_add]

theorem lin_gs (n : Nat) : gs (fun n => n + 1) n = 2 * (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => show n + 1 + (n + 2 + 1) = 2 * (n + 1 + 1); lib_nat

theorem base0 (w : Nat → Nat) (R : Nat) : sN (fun n => w n * Bf 0 n) (R + 1) = w 0 := by
  rw [sN_front, sN_zero (fun r => w (r + 1) * Bf 0 (r + 1)) R (fun r _ => by
    show w (r + 1) * 0 = 0; exact Nat.mul_zero _)]
  show w 0 * 1 + 0 = w 0
  rw [Nat.mul_one]; rfl

/-- **Dimension sum: Σ_(n≤R) (n + 1) Bf(m, n) = 2^m for m ≤ R.** -/
theorem dim_sum (R : Nat) : ∀ m, m ≤ R → sN (fun n => (n + 1) * Bf m n) (R + 1) = 2 ^ m
  | 0, _ => base0 (fun n => n + 1) R
  | m + 1, h => by
    rw [transfer (fun n => n + 1) m R h,
      sN_congr _ (fun n => 2 * ((n + 1) * Bf m n)) (fun n => by rw [lin_gs]; generalize Bf m n = b; lib_nat) (R + 1),
      sN_mul_left, dim_sum R m (Nat.le_of_succ_le h)]
    show 2 * 2 ^ m = 2 ^ m * 2
    generalize 2 ^ m = p; lib_nat

/-- The cubic weight n(n+1)(n+2). -/
def cub (n : Nat) : Nat := n * (n + 1) * (n + 2)

/-- **w(n − 1) + w(n + 1) = 2 w(n) + 6(n + 1) for w = cub.** -/
theorem cub_gs (n : Nat) : gs cub n = 2 * cub n + 6 * (n + 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    show n * (n + 1) * (n + 2) + (n + 2) * (n + 2 + 1) * (n + 2 + 2) = 2 * ((n + 1) * (n + 1 + 1) * (n + 1 + 2)) + 6 * (n + 1 + 1)
    lib_nat

theorem sN_add' (f g : Nat → Nat) (R : Nat) : sN (fun n => f n + g n) R = sN f R + sN g R := sN_add f g R

/-- **Casimir moment: Σ_(n≤R) n(n+1)(n+2) Bf(m, n) = 3 m 2^m for m ≤ R.** -/
theorem cas_sum (R : Nat) : ∀ m, m ≤ R → sN (fun n => cub n * Bf m n) (R + 1) = 3 * m * 2 ^ m
  | 0, _ => by rw [base0 cub R]; rfl
  | m + 1, h => by
    rw [transfer cub m R h,
      sN_congr _ (fun n => 2 * (cub n * Bf m n) + 6 * ((n + 1) * Bf m n)) (fun n => by
        rw [cub_gs]; generalize cub n = c; generalize Bf m n = b; lib_nat) (R + 1),
      sN_add', sN_mul_left, sN_mul_left, cas_sum R m (Nat.le_of_succ_le h), dim_sum R m (Nat.le_of_succ_le h)]
    show _ = 3 * (m + 1) * (2 ^ m * 2)
    generalize 2 ^ m = p
    lib_nat

/-- **Spot checks at m = 5.** -/
theorem mom_check : sN (fun n => (n + 1) * Bf 5 n) 6 = 32 ∧ sN (fun n => cub n * Bf 5 n) 6 = 480 := by decide

end LibSU2BfMoments

#print axioms LibSU2BfMoments.transfer
#print axioms LibSU2BfMoments.sN_mul_left
#print axioms LibSU2BfMoments.lin_gs
#print axioms LibSU2BfMoments.base0
#print axioms LibSU2BfMoments.dim_sum
#print axioms LibSU2BfMoments.cub_gs
#print axioms LibSU2BfMoments.sN_add'
#print axioms LibSU2BfMoments.cas_sum
#print axioms LibSU2BfMoments.mom_check
