/-
  lib/LegMul.lean — T46 shared library, cycle 212: multiplicativity of QRChain.legB (bridge to LibLeg.leg).

    legB_sq_iff      legB (k m + 1) a = true ↔ ∃ b : ℤ/p, b b = mk a
    leg_ne_zero      a ≠ 0 ⇒ leg a ≠ 0
    leg_legB         p ∤ a ⇒ leg (mk a) = (legB p a ? 1 : −1)
    legB_mul         p = 2m+3 prime, p ∤ a, p ∤ b ⇒ legB p (a b) = (legB p a == legB p b)
  Lean 4 core only, no axioms.
-/
import lib.LegPm
import lib.Legendre

namespace LibLegMul
open LibMod LibEulerCrit LibZp LibFTAB LibBoolNat LibLeg LibLegPm

variable (m : Nat)

theorem legB_sq_iff (a : Nat) :
    QRChain.legB (k m + 1) a = true ↔ ∃ b : ZN (k m), (znR (k m)).mul b b = mk (k m) a :=
  (QRChain.legB_iff (k m) a).trans ⟨fun ⟨x, hx⟩ => (sq_zn_iff _ a).2 ⟨x, by rw [← rem_eq_md, ← rem_eq_md]; exact hx⟩,
    fun h => match (sq_zn_iff _ a).1 h with | ⟨x, hx⟩ => ⟨x, by rw [rem_eq_md, rem_eq_md]; exact hx⟩⟩

theorem leg_ne_zero {a : ZN (k m)} (ha : a ≠ (znR (k m)).zero) : leg m a ≠ 0 := by
  intro h
  unfold leg at h
  rw [ite_f ha] at h
  cases Decidable.em (LibRing.pw (znR (k m)) a (m + 1) = (znR (k m)).one) with
  | inl h1 => rw [ite_t h1] at h; exact absurd h (by decide)
  | inr h1 => rw [ite_f h1] at h; exact absurd h (by decide)

variable (hp : Prime1 (k m))
include hp

theorem leg_legB {a : Nat} (ha : mk (k m) a ≠ (znR (k m)).zero) :
    leg m (mk (k m) a) = cond (QRChain.legB (k m + 1) a) 1 (-1) := by
  have hiff := legB_sq_iff m a
  have h1 := leg_one_iff m hp (mk (k m) a) ha
  cases hl : QRChain.legB (k m + 1) a
  · rcases leg_cases m (mk (k m) a) with h0 | h | h
    · exact absurd h0 (leg_ne_zero m ha)
    · rw [hiff.2 (h1.1 h)] at hl; exact Bool.noConfusion hl
    · exact h
  · exact h1.2 (hiff.1 hl)

theorem legB_mul {a b : Nat} (ha : mk (k m) a ≠ (znR (k m)).zero) (hb : mk (k m) b ≠ (znR (k m)).zero) :
    QRChain.legB (k m + 1) (a * b) = (QRChain.legB (k m + 1) a == QRChain.legB (k m + 1) b) := by
  have emk : mk (k m) (a * b) = (znR (k m)).mul (mk (k m) a) (mk (k m) b) := by
    apply LibMod.ext; show md _ (a * b) = md _ (md _ a * md _ b); exact md_mul (pos (k m)) a b
  have hlm := leg_mul m hp (mk (k m) a) (mk (k m) b)
  rw [← emk, leg_legB m hp ha, leg_legB m hp hb] at hlm
  have hab : mk (k m) (a * b) ≠ (znR (k m)).zero := fun e => by
    rw [e, leg_zero] at hlm
    cases h1 : QRChain.legB (k m + 1) a <;> cases h2 : QRChain.legB (k m + 1) b <;> rw [h1, h2] at hlm <;>
      exact absurd hlm (by decide)
  rw [leg_legB m hp hab] at hlm
  cases h3 : QRChain.legB (k m + 1) (a * b) <;> cases h1 : QRChain.legB (k m + 1) a <;>
    cases h2 : QRChain.legB (k m + 1) b <;> rw [h3, h1, h2] at hlm <;> first | rfl | exact absurd hlm (by decide)

end LibLegMul

#print axioms LibLegMul.leg_legB
#print axioms LibLegMul.legB_mul

#print axioms LibLegMul.legB_sq_iff
#print axioms LibLegMul.leg_ne_zero
