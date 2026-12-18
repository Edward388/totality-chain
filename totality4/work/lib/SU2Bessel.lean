/-
  lib/SU2Bessel.lean — T46 shared library: closed form of the SU(2) multiplicities Bf(m, n) (lib/SatoTateExp) and the
  Bessel-type recurrence of the character coefficients of exp(beta chi_1) (Wilson action character expansion).
    add_rc       a + c = b + c -> a = b   (by hand, no propext)
    cB_C, Bf_ballot   bridges to lib/ABallot.cB, lib/ASU2Mom.ballot
    Bf_closed    Bf(n + 2s, n) + C(n + 2s, s − 1) = C(n + 2s, s)   (stated with C(n + 2s, n + s + 1))
    hook         (n + s + 1) Bf(n + 2s, n) = (n + 1) C(n + 2s, s)
    ratio        (n + 3) s Bf(n + 2s, n) = (n + 1)(n + s + 2) Bf(n + 2s, n + 2)
    bessel       m = n + 2s  ->  (m + 1)(n + 3) Bf(m, n) = (n + 1)(n + 3) Bf(m + 1, n + 1) + (m + 1)(n + 1) Bf(m, n + 2)
                 (coefficient form of I_(v−1) − I_(v+1) = (2v/x) I_v for c_n(beta) = Σ_m Bf(m, n) beta^m / m!)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ABallot
import lib.CentralBinom
import lib.BinomSym
import lib.SU2WalkReflect

namespace LibSU2Bessel
open LibBinom LibSatoTateExp

theorem add_rc {a b : Nat} : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_rc c (Nat.succ.inj h)

theorem cB_C : ∀ n k, LibABallot.cB n k = C n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by
    show LibABallot.cB n k + LibABallot.cB n (k + 1) = C n k + C n (k + 1)
    rw [cB_C n k, cB_C n (k + 1)]

theorem Bf_ballot : ∀ m n, Bf m n = LibASU2Mom.ballot m n
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | m + 1, 0 => by
    show Bf m 1 = LibASU2Mom.ballot m 1
    exact Bf_ballot m 1
  | m + 1, n + 1 => by
    show Bf m (n + 2) + Bf m n = LibASU2Mom.ballot m n + LibASU2Mom.ballot m (n + 2)
    rw [Bf_ballot m n, Bf_ballot m (n + 2), Nat.add_comm]

/-- **Bf(n + 2s, n) + C(n + 2s, n + s + 1) = C(n + 2s, s).** -/
theorem Bf_closed (n s : Nat) : Bf (n + 2 * s) n + C (n + 2 * s) (n + s + 1) = C (n + 2 * s) s := by
  rw [Bf_ballot, ← cB_C, ← cB_C]; exact LibABallot.ballot_closed n s

/-- (t + 1) C(N, t + 1) = (n + t + 2) C(N, t) for N = n + 2(t + 1). -/
theorem abs_c (n t : Nat) : (t + 1) * C (n + 2 * (t + 1)) (t + 1) = (n + t + 2) * C (n + 2 * (t + 1)) t := by
  have e := LibCentralBinom.absorb_sub (n + 2 * (t + 1)) t
  apply add_rc ((t + 1) * C (n + 2 * (t + 1)) t)
  have f : (n + t + 2) * C (n + 2 * (t + 1)) t + (t + 1) * C (n + 2 * (t + 1)) t
      = (n + 2 * (t + 1) + 1) * C (n + 2 * (t + 1)) t := by
    generalize C (n + 2 * (t + 1)) t = b; lib_nat
  rw [f, ← e]
  generalize C (n + 2 * (t + 1)) t = b; generalize C (n + 2 * (t + 1)) (t + 1) = c; lib_nat

/-- (n + t + 3) C(N, n + t + 3) = t C(N, t) for N = n + 2(t + 1). -/
theorem abs_a (n t : Nat) : (n + t + 3) * C (n + 2 * (t + 1)) (n + t + 3) = t * C (n + 2 * (t + 1)) t := by
  have e := LibCentralBinom.absorb_sub (n + 2 * (t + 1)) (n + t + 2)
  have sy : C (n + 2 * (t + 1)) (n + t + 2) = C (n + 2 * (t + 1)) t :=
    LibBinomSym.C_symm_add _ _ _ (by lib_nat)
  rw [sy, show n + t + 2 + 1 = n + t + 3 from rfl] at e
  apply add_rc ((n + t + 3) * C (n + 2 * (t + 1)) t)
  have f : t * C (n + 2 * (t + 1)) t + (n + t + 3) * C (n + 2 * (t + 1)) t
      = (n + 2 * (t + 1) + 1) * C (n + 2 * (t + 1)) t := by
    generalize C (n + 2 * (t + 1)) t = b; lib_nat
  rw [f, ← e]
  generalize C (n + 2 * (t + 1)) t = b; generalize C (n + 2 * (t + 1)) (n + t + 3) = a; lib_nat

/-- X + C(N, t) = C(N, t + 1) with X = Bf(N, n), N = n + 2(t + 1). -/
theorem cl1 (n t : Nat) : Bf (n + 2 * (t + 1)) n + C (n + 2 * (t + 1)) t = C (n + 2 * (t + 1)) (t + 1) := by
  have h := Bf_closed n (t + 1)
  rw [LibBinomSym.C_symm_add (n + 2 * (t + 1)) (n + (t + 1) + 1) t (by lib_nat)] at h
  exact h

/-- Y + C(N, n + t + 3) = C(N, t) with Y = Bf(N, n + 2). -/
theorem cl2 (n t : Nat) : Bf (n + 2 * (t + 1)) (n + 2) + C (n + 2 * (t + 1)) (n + t + 3) = C (n + 2 * (t + 1)) t := by
  have h := Bf_closed (n + 2) t
  rw [show n + 2 + 2 * t = n + 2 * (t + 1) by lib_nat, show n + 2 + t + 1 = n + t + 3 by lib_nat] at h
  exact h

/-- **Hook formula: (n + s + 1) Bf(n + 2s, n) = (n + 1) C(n + 2s, s).** -/
theorem hook (n : Nat) : ∀ s, (n + s + 1) * Bf (n + 2 * s) n = (n + 1) * C (n + 2 * s) s
  | 0 => by
    show (n + 0 + 1) * Bf n n = (n + 1) * C n 0
    rw [Bf_diag2, C_zero_right]
  | t + 1 => by
    have h1 := cl1 n t
    have hc := abs_c n t
    generalize Bf (n + 2 * (t + 1)) n = X at h1 ⊢
    generalize C (n + 2 * (t + 1)) t = b at h1 hc
    generalize C (n + 2 * (t + 1)) (t + 1) = c at h1 hc ⊢
    apply add_rc ((t + 1) * c)
    have g : (n + (t + 1) + 1) * X + (t + 1) * c = (n + t + 2) * (X + b) := by
      rw [hc]; lib_nat
    rw [g, h1]; lib_nat

/-- **Ratio of neighbouring multiplicities: (n + 3) s Bf(n + 2s, n) = (n + 1)(n + s + 2) Bf(n + 2s, n + 2).** -/
theorem ratio (n : Nat) : ∀ s, (n + 3) * s * Bf (n + 2 * s) n = (n + 1) * (n + s + 2) * Bf (n + 2 * s) (n + 2)
  | 0 => by
    show (n + 3) * 0 * Bf n n = (n + 1) * (n + 0 + 2) * Bf n (n + 2)
    rw [LibSU2WalkReflect.Bf_far n (n + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_self n)), Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]
  | t + 1 => by
    have h1 := cl1 n t
    have h2 := cl2 n t
    have hc := abs_c n t
    have ha := abs_a n t
    generalize Bf (n + 2 * (t + 1)) n = X at h1 ⊢
    generalize Bf (n + 2 * (t + 1)) (n + 2) = Y at h2 ⊢
    generalize C (n + 2 * (t + 1)) t = b at h1 h2 hc ha
    generalize C (n + 2 * (t + 1)) (t + 1) = c at h1 hc
    generalize C (n + 2 * (t + 1)) (n + t + 3) = a at h2 ha
    -- (n + 3)(t + 1) X = (n + 3)(n + 1) b
    have L : (n + 3) * (t + 1) * X = (n + 3) * (n + 1) * b := by
      apply add_rc ((n + 3) * (t + 1) * b)
      have g : (n + 3) * (t + 1) * X + (n + 3) * (t + 1) * b = (n + 3) * ((t + 1) * c) := by
        rw [← h1]; lib_nat
      rw [g, hc]; lib_nat
    -- (n + 1)(n + t + 3) Y = (n + 3)(n + 1) b
    have M : (n + 1) * (n + (t + 1) + 2) * Y = (n + 3) * (n + 1) * b := by
      apply add_rc ((n + 1) * ((n + t + 3) * a))
      have g : (n + 1) * (n + (t + 1) + 2) * Y + (n + 1) * ((n + t + 3) * a) = (n + 1) * (n + t + 3) * b := by
        rw [← h2]; lib_nat
      rw [g, ha]; lib_nat
    rw [M, ← L]

/-- **Bessel-type recurrence: m = n + 2s implies
    (m + 1)(n + 3) Bf(m, n) = (n + 1)(n + 3) Bf(m + 1, n + 1) + (m + 1)(n + 1) Bf(m, n + 2).** -/
theorem bessel (n s : Nat) :
    (n + 2 * s + 1) * (n + 3) * Bf (n + 2 * s) n
      = (n + 1) * (n + 3) * Bf (n + 2 * s + 1) (n + 1) + (n + 2 * s + 1) * (n + 1) * Bf (n + 2 * s) (n + 2) := by
  have r := ratio n s
  rw [Bf_succ_succ]
  generalize Bf (n + 2 * s) n = X at r ⊢
  generalize Bf (n + 2 * s) (n + 2) = Y at r ⊢
  have e1 : (n + 2 * s + 1) * (n + 3) * X = (n + 1) * (n + 3) * X + 2 * ((n + 3) * s * X) := by lib_nat
  have e2 : (n + 1) * (n + 3) * (Y + X) + (n + 2 * s + 1) * (n + 1) * Y
      = (n + 1) * (n + 3) * X + 2 * ((n + 1) * (n + s + 2) * Y) := by lib_nat
  rw [e1, e2, r]

/-- **Spot checks: Bf(6, 0) = 5, Bf(6, 2) = 9, hook at (n, s) = (0, 3), bessel at (n, s) = (0, 3).** -/
theorem bessel_check : Bf 6 0 = 5 ∧ Bf 6 2 = 9 ∧ 4 * Bf 6 0 = 1 * C 6 3 ∧ 7 * 3 * Bf 6 0 = 1 * 3 * Bf 7 1 + 7 * 1 * Bf 6 2 := by
  decide

end LibSU2Bessel

#print axioms LibSU2Bessel.add_rc
#print axioms LibSU2Bessel.cB_C
#print axioms LibSU2Bessel.Bf_ballot
#print axioms LibSU2Bessel.Bf_closed
#print axioms LibSU2Bessel.abs_c
#print axioms LibSU2Bessel.abs_a
#print axioms LibSU2Bessel.cl1
#print axioms LibSU2Bessel.cl2
#print axioms LibSU2Bessel.hook
#print axioms LibSU2Bessel.ratio
#print axioms LibSU2Bessel.bessel
#print axioms LibSU2Bessel.bessel_check
