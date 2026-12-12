/-
  lang/NonDeg11 — T51 / G4 (b1) at all n, (pp2) step (h2) in ℕ: **the gradient of a² + ab + 3b² + 1 does not vanish
  mod p at a root, for p ∤ 11**:
    nondeg   p prime, p ∤ 11, p | a² + ab + 3b² + 1  ⇒  ¬ (p | 2a + b ∧ p | a + 6b)
  (11a + (a + 6b) = 6(2a + b), 11b + (2a + b) = 2(a + 6b), Euclid, then p | 1.)  This is what makes the linear count
  (lang/LinCountAll) apply in the Hensel fibre count.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import FTAChain
import lib.Semi

namespace NonDeg11

open FTAChain

theorem nondeg (j a b : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h11 : ¬ Dv (j + 1 + 1) 11)
    (hnf : Dv (j + 1 + 1) (a * a + a * b + 3 * (b * b) + 1))
    (hu : Dv (j + 1 + 1) (2 * a + b)) (hv : Dv (j + 1 + 1) (a + 6 * b)) : False := by
  have h11a : Dv (j + 1 + 1) (11 * a) := by
    apply dv_sub (j + 1) (a + 6 * b) (11 * a) hv
    rw [show a + 6 * b + 11 * a = 6 * (2 * a + b) by lib_nat]
    exact dv_mul_left 6 _ _ hu
  have h11b : Dv (j + 1 + 1) (11 * b) := by
    apply dv_sub (j + 1) (2 * a + b) (11 * b) hu
    rw [show 2 * a + b + 11 * b = 2 * (a + 6 * b) by lib_nat]
    exact dv_mul_left 2 _ _ hv
  have ha : Dv (j + 1 + 1) a := by
    rcases euclid_core j 10 a hpr h11a with h | h
    · exact absurd h h11
    · exact h
  have hb : Dv (j + 1 + 1) b := by
    rcases euclid_core j 10 b hpr h11b with h | h
    · exact absurd h h11
    · exact h
  have hX : Dv (j + 1 + 1) (a * a + a * b + 3 * (b * b)) :=
    dv_add _ _ _ (dv_add _ _ _ (dv_mul_left a _ _ ha) (dv_mul_left a _ _ hb)) (dv_mul_left 3 _ _ (dv_mul_left b _ _ hb))
  exact dv_one_absurd j (dv_sub (j + 1) _ 1 hX hnf)

end NonDeg11

#print axioms NonDeg11.nondeg
