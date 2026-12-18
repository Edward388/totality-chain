/-
  lib/SU2BfMoments2.lean — T46 shared library: more weighted sums of the SU(2) multiplicities Bf(m, n).
  S_m = Σ_(n≤R) Bf(m, n) counts the irreducible summands of (C^2)^(⊗m) with multiplicity.
    tot_rec      m + 1 ≤ R  ->  S_(m+1) + Bf(m, 0) = 2 S_m
    central      2j + 1 ≤ R  ->  S_(2j) = C(2j, j)  and  S_(2j+1) = C(2j+1, j+1)
    quart_gs     q(n) = (n+1) (n(n+2))^2:  q(n − 1) + q(n + 1) = 2 q(n) + 20 n(n+1)(n+2) + 18 (n + 1)
    quart_sum    m ≤ R  ->  Σ_(n≤R) (n+1) (n(n+2))^2 Bf(m, n) + 6 m 2^m = 15 m^2 2^m
                 (second Casimir moment of the dimension-weighted decomposition: heat-kernel coefficient)
    mom2_check   spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2BfMoments
import lib.SU2Bessel

namespace LibSU2BfMoments2
open LibSatoTateExp (Bf Bf_odd)
open LibSU2WalkImages LibSU2BfConv LibSU2BfMoments LibBinom

/-- S_m = Σ_(n≤R) Bf(m, n). -/
def S (R m : Nat) : Nat := sN (fun n => Bf m n) (R + 1)

theorem one_gs (n : Nat) : gs (fun _ => 1) (n + 1) = 2 := rfl

/-- **S_(m+1) + Bf(m, 0) = 2 S_m for m + 1 ≤ R.** -/
theorem tot_rec (R m : Nat) (h : m + 1 ≤ R) : S R (m + 1) + Bf m 0 = 2 * S R m := by
  have t := transfer (fun _ => 1) m R h
  rw [sN_congr (fun n => 1 * Bf (m + 1) n) (fun n => Bf (m + 1) n) (fun n => Nat.one_mul _) (R + 1)] at t
  show sN (fun n => Bf (m + 1) n) (R + 1) + Bf m 0 = 2 * sN (fun n => Bf m n) (R + 1)
  rw [t, sN_front (fun n => gs (fun _ => 1) n * Bf m n) R, sN_front (fun n => Bf m n) R, sN_congr (fun r => gs (fun _ => 1) (r + 1) * Bf m (r + 1)) (fun r => 2 * Bf m (r + 1))
    (fun r => by rw [one_gs]) R, sN_mul_left]
  show gs (fun _ => 1) 0 * Bf m 0 + 2 * sN (fun r => Bf m (r + 1)) R + Bf m 0 = 2 * (Bf m 0 + sN (fun r => Bf m (r + 1)) R)
  show 1 * Bf m 0 + 2 * sN (fun r => Bf m (r + 1)) R + Bf m 0 = 2 * (Bf m 0 + sN (fun r => Bf m (r + 1)) R)
  generalize Bf m 0 = a; generalize sN (fun r => Bf m (r + 1)) R = b
  lib_nat

theorem S_zero (R : Nat) : S R 0 = 1 := by
  have h := base0 (fun _ => 1) R
  rw [sN_congr (fun n => 1 * Bf 0 n) (fun n => Bf 0 n) (fun n => Nat.one_mul _) (R + 1)] at h
  exact h

/-- **Total counts are central binomials: S_(2j) = C(2j, j), S_(2j+1) = C(2j+1, j+1).** -/
theorem central (R : Nat) : ∀ j, j + j + 1 ≤ R → S R (j + j) = C (j + j) j ∧ S R (j + j + 1) = C (j + j + 1) (j + 1)
  | 0, h => by
    have r := tot_rec R 0 h
    rw [S_zero] at r
    refine ⟨S_zero R, ?_⟩
    exact LibSU2Bessel.add_rc 1 r
  | j + 1, h => by
    have ih := central R j (Nat.le_trans (Nat.le.intro (k := 2) (by lib_nat)) h)
    have r1 := tot_rec R (j + j + 1) (Nat.le_trans (Nat.le.intro (k := 1) (by lib_nat)) h)
    have r2 := tot_rec R (j + 1 + (j + 1)) h
    have odd0 : Bf (j + j + 1) 0 = 0 := by rw [show j + j + 1 = 2 * j + 1 by lib_nat]; exact Bf_odd j
    have sy : C (j + j + 1) j = C (j + j + 1) (j + 1) := LibBinomSym.C_symm_add _ _ _ (by lib_nat)
    have e1 : S R (j + 1 + (j + 1)) = C (j + 1 + (j + 1)) (j + 1) := by
      rw [odd0, Nat.add_zero, ih.2, show j + j + 1 + 1 = j + 1 + (j + 1) by lib_nat] at r1
      rw [r1, show j + 1 + (j + 1) = (j + j + 1) + 1 by lib_nat, pascal (j + j + 1) j, sy]
      generalize C (j + j + 1) (j + 1) = c; lib_nat
    refine ⟨e1, ?_⟩
    have cl := LibSU2Bessel.Bf_closed 0 (j + 1)
    rw [show 0 + 2 * (j + 1) = j + 1 + (j + 1) by lib_nat, show 0 + (j + 1) + 1 = j + 2 by lib_nat] at cl
    rw [e1] at r2
    apply LibSU2Bessel.add_rc (Bf (j + 1 + (j + 1)) 0)
    rw [r2, show j + 1 + (j + 1) + 1 = (j + 1 + (j + 1)) + 1 from rfl, pascal, ← cl]
    generalize Bf (j + 1 + (j + 1)) 0 = b; generalize C (j + 1 + (j + 1)) (j + 1 + 1) = c
    lib_nat

/-- The quartic weight (n+1) (n(n+2))^2. -/
def quart (n : Nat) : Nat := (n + 1) * (n * (n + 2)) * (n * (n + 2))

/-- **q(n − 1) + q(n + 1) = 2 q(n) + 20 n(n+1)(n+2) + 18 (n + 1).** -/
theorem quart_gs (n : Nat) : gs quart n = 2 * quart n + 20 * cub n + 18 * (n + 1) := by
  cases n with
  | zero => rfl
  | succ n =>
    show (n + 1) * (n * (n + 2)) * (n * (n + 2)) + (n + 2 + 1) * ((n + 2) * (n + 2 + 2)) * ((n + 2) * (n + 2 + 2))
      = 2 * ((n + 1 + 1) * ((n + 1) * (n + 1 + 2)) * ((n + 1) * (n + 1 + 2))) + 20 * ((n + 1) * (n + 1 + 1) * (n + 1 + 2))
        + 18 * (n + 1 + 1)
    lib_nat

/-- **Second Casimir moment: Σ_(n≤R) (n+1)(n(n+2))^2 Bf(m, n) + 6 m 2^m = 15 m^2 2^m for m ≤ R.** -/
theorem quart_sum (R : Nat) : ∀ m, m ≤ R → sN (fun n => quart n * Bf m n) (R + 1) + 6 * m * 2 ^ m = 15 * (m * m) * 2 ^ m
  | 0, _ => by rw [base0 quart R]; rfl
  | m + 1, h => by
    have ih := quart_sum R m (Nat.le_of_succ_le h)
    rw [transfer quart m R h,
      sN_congr _ (fun n => 2 * (quart n * Bf m n) + (20 * (cub n * Bf m n) + 18 * ((n + 1) * Bf m n))) (fun n => by
        rw [quart_gs]; generalize quart n = c; generalize cub n = d; generalize Bf m n = b; lib_nat) (R + 1),
      sN_add', sN_add', sN_mul_left, sN_mul_left, sN_mul_left, cas_sum R m (Nat.le_of_succ_le h),
      dim_sum R m (Nat.le_of_succ_le h)]
    show _ + 6 * (m + 1) * (2 ^ m * 2) = 15 * ((m + 1) * (m + 1)) * (2 ^ m * 2)
    generalize sN (fun n => quart n * Bf m n) (R + 1) = A at ih ⊢
    generalize 2 ^ m = p at ih ⊢
    have e : 2 * A + (20 * (3 * m * p) + 18 * p) + 6 * (m + 1) * (p * 2)
        = 2 * (A + 6 * m * p) + 60 * m * p + 30 * p := by lib_nat
    rw [e, ih]; lib_nat

/-- **Spot checks: S_6 = 20 = C(6, 3), S_7 = 35, and the quartic moment at m = 4.** -/
theorem mom2_check : S 8 6 = 20 ∧ S 8 7 = 35 ∧ sN (fun n => quart n * Bf 4 n) 5 + 6 * 4 * 16 = 15 * 16 * 16 := by
  decide

end LibSU2BfMoments2

#print axioms LibSU2BfMoments2.one_gs
#print axioms LibSU2BfMoments2.tot_rec
#print axioms LibSU2BfMoments2.S_zero
#print axioms LibSU2BfMoments2.central
#print axioms LibSU2BfMoments2.quart_gs
#print axioms LibSU2BfMoments2.quart_sum
#print axioms LibSU2BfMoments2.mom2_check
