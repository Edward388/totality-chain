/-
  lib/acc/AccFieldCost1.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count, piece F1:
  the exponent of the Kummer/Artin–Schreier tower degD of AccFieldTowerD is bounded by an explicit recursion TD.
    TD                    TD 0 n = 1, TD (B+1) n = p · TD B ((n / p)·(p − 1)) for n ≥ 2 (p = lpk n + 2, least prime factor)
    step_e_le             one step multiplies the exponent by at most r1 + 1
    degD_e_le             (degD F0 B n).e ≤ F0.e · TD B n
    TD_pos                1 ≤ TD B n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMcspSelf
import lib.acc.AccSeedD

namespace LibAccFieldCost1
open DetChain LibRing LibTPoly LibKumTower LibKumTowerList LibAccFieldStepD LibAccFieldTowerD LibAccFactorD LibMod

/-- the tower exponent recursion. -/
def TD : Nat → Nat → Nat
  | 0, _ => 1
  | B + 1, n => match Nat.decLe 2 n with
    | isFalse _ => 1
    | isTrue _ => (lpk n + 2) * TD B (dv (lpk n + 2) n * (lpk n + 1))

theorem TD_pos : ∀ B n, 1 ≤ TD B n
  | 0, _ => Nat.le_refl 1
  | B + 1, n => by
    unfold TD
    cases Nat.decLe 2 n with
    | isFalse _ => exact Nat.le_refl 1
    | isTrue _ => exact Nat.mul_le_mul (Nat.le_add_left 1 _) (TD_pos B _)

theorem step_e_le {R : Type} (F : FFData R) (r1 : Nat) (hN : 1 ≤ r1) (hr : LibZp.Prime1 r1) :
    (stepD F r1 hN hr).2.e ≤ F.e * (r1 + 1) := by
  unfold stepD
  cases h : Nat.decEq r1 F.p1 with
  | isTrue e => show F.e * (F.p1 + 1) ≤ F.e * (r1 + 1); rw [e]; exact Nat.le_refl _
  | isFalse _ =>
    cases Nat.decEq (LibMod.md (r1 + 1) (usz F)) 0 with
    | isTrue _ => exact Nat.le_refl _
    | isFalse _ => exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one F.e).symm) (Nat.mul_le_mul_left _ (Nat.le_add_left 1 r1))

theorem degD_e_le {R : Type} (F0 : FFData R) : ∀ B n, (degD F0 B n).2.e ≤ F0.e * TD B n
  | 0, _ => Nat.le_of_eq (Nat.mul_one _).symm
  | B + 1, n => by
    show (match Nat.decLe 2 n with
      | isFalse _ => (⟨R, F0⟩ : Σ T : Type, FFData T)
      | isTrue h2 => stepD (degD F0 B (dv (lpk n + 2) n * (lpk n + 1))).2 (lpk n + 1) (Nat.le_add_left 1 _)
          (LibPrimeB.prime1_of_prime (prime_lpk n h2))).2.e ≤
      F0.e * (match Nat.decLe 2 n with
        | isFalse _ => 1
        | isTrue _ => (lpk n + 2) * TD B (dv (lpk n + 2) n * (lpk n + 1)))
    cases Nat.decLe 2 n with
    | isFalse _ => exact Nat.le_of_eq (Nat.mul_one _).symm
    | isTrue h2 =>
      refine Nat.le_trans (step_e_le _ _ _ _) ?_
      have ih := degD_e_le F0 B (dv (lpk n + 2) n * (lpk n + 1))
      refine Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.le_of_eq ?_)
      generalize F0.e = a; generalize TD B (dv (lpk n + 2) n * (lpk n + 1)) = b; generalize lpk n = c
      show a * b * (c + 1 + 1) = a * ((c + 2) * b)
      lib_nat

end LibAccFieldCost1

#print axioms LibAccFieldCost1.TD_pos
#print axioms LibAccFieldCost1.step_e_le
#print axioms LibAccFieldCost1.degD_e_le
