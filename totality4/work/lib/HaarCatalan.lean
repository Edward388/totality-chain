/-
  lib/HaarCatalan.lean — T46 shared library, cycle 719 (G606, G607): SU(2) Haar moments = Catalan numbers (any m).

    ballot        pcN (k + 2j + 2) k + C(k + 2j + 2, j) = C(k + 2j + 2, j + 1)   (ballot numbers, no subtraction)
    haar_catalan  pcN (2m + 2) 0 + C(2m + 2, m) = C(2m + 2, m + 1)   (∫ tr(g)^{2m+2} dg = Catalan C_{m+1})
  agent3 SU(2) Haar moments (SU2Cassini.haar_moments has only the values for m ≤ 4).
  Lean 4 core only, no axioms.
-/
import lib.SU2Cassini
import lib.BinomSym

namespace LibHaarCatalan
open LibSU2Nat LibBinom

theorem ballot : ∀ (j k : Nat), pcN (k + 2 * j + 2) k + C (k + 2 * j + 2) j = C (k + 2 * j + 2) (j + 1)
  | 0, k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show k + 1 + 2 * 0 + 2 = (k + 2 * 0 + 2) + 1 by lib_nat]
      show pcN (k + 2 * 0 + 2) k + pcN (k + 2 * 0 + 2) (k + 2) + C (k + 2 * 0 + 2 + 1) 0 = C (k + 2 * 0 + 2) 0 + C (k + 2 * 0 + 2) 1
      rw [show pcN (k + 2 * 0 + 2) (k + 2) = 1 from by rw [show k + 2 * 0 + 2 = k + 2 by lib_nat]; exact LibSU2Comb.pcN_diag (k + 2),
        C_zero_right, C_zero_right, ← ih, C_zero_right]
      lib_nat
  | j + 1, k => by
    induction k with
    | zero =>
      rw [show 0 + 2 * (j + 1) + 2 = (1 + 2 * j + 2) + 1 by lib_nat]
      show pcN (1 + 2 * j + 2) 1 + (C (1 + 2 * j + 2) j + C (1 + 2 * j + 2) (j + 1)) = C (1 + 2 * j + 2) (j + 1) + C (1 + 2 * j + 2) (j + 2)
      have ih := ballot j 1
      have hs : C (1 + 2 * j + 2) (j + 2) = C (1 + 2 * j + 2) (j + 1) := LibBinomSym.C_symm_add _ _ _ (by lib_nat)
      rw [hs, ← ih]; lib_nat
    | succ k ihk =>
      rw [show k + 1 + 2 * (j + 1) + 2 = (k + 2 * (j + 1) + 2) + 1 by lib_nat]
      show pcN (k + 2 * (j + 1) + 2) k + pcN (k + 2 * (j + 1) + 2) (k + 2) + (C (k + 2 * (j + 1) + 2) j + C (k + 2 * (j + 1) + 2) (j + 1))
        = C (k + 2 * (j + 1) + 2) (j + 1) + C (k + 2 * (j + 1) + 2) (j + 2)
      have ih2 := ballot j (k + 2)
      rw [show k + 2 + 2 * j + 2 = k + 2 * (j + 1) + 2 by lib_nat] at ih2
      rw [← ihk, ← ih2]; lib_nat

/-- **Haar moments = Catalan.** -/
theorem haar_catalan (m : Nat) : pcN (2 * m + 2) 0 + C (2 * m + 2) m = C (2 * m + 2) (m + 1) := by
  have h := ballot m 0
  rw [show 0 + 2 * m + 2 = 2 * m + 2 by lib_nat] at h
  exact h

end LibHaarCatalan

#print axioms LibHaarCatalan.ballot
#print axioms LibHaarCatalan.haar_catalan
