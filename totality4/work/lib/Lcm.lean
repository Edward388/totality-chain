/-
  lib/Lcm.lean — T46 shared library, cycle 187: least common multiple.

    lcm a b             a · (b / gcd(a, b))   (verified quotient LibDivSum.cof)
    dvd_lcm_left/right  a ∣ lcm, b ∣ lcm
    lcm_dvd             a ∣ c, b ∣ c ⇒ lcm ∣ c       (a, b > 0)
    gcd_mul_lcm         gcd · lcm = a b
  Lean 4 core only, no axioms.
-/
import lib.GcdMul
import lib.DivSum
import lib.Burnside

namespace LibLcm
open LibFastGcd LibGcd LibGcdMul LibDivSum

def lcm (a b : Nat) : Nat := a * cof b (fgcd a b)

variable {a b : Nat} (ha : 0 < a) (hb : 0 < b)

include hb in
theorem cof_eq : fgcd a b * cof b (fgcd a b) = b := cof_spec (fgcd_pos hb) (fgcd_dvd_right a b)

theorem dvd_lcm_left : a ∣ lcm a b := ⟨cof b (fgcd a b), rfl⟩

include hb in
theorem dvd_lcm_right : b ∣ lcm a b := by
  show b ∣ a * cof b (fgcd a b)
  obtain ⟨u, hu⟩ := fgcd_dvd_left a b
  have e := cof_eq hb (a := a)
  generalize fgcd a b = g at hu e ⊢
  generalize cof b g = c at e ⊢
  exact ⟨u, by show a * c = b * u; rw [← e, hu]; lib_nat⟩

include hb in
theorem gcd_mul_lcm : fgcd a b * lcm a b = a * b := by
  show fgcd a b * (a * cof b (fgcd a b)) = a * b
  have e := cof_eq hb (a := a)
  generalize fgcd a b = g at e ⊢
  generalize cof b g = c at e ⊢
  rw [← e]; lib_nat

include ha hb in
/-- **lcm divides every common multiple.** -/
theorem lcm_dvd {c : Nat} (h1 : a ∣ c) (h2 : b ∣ c) : lcm a b ∣ c := by
  show a * cof b (fgcd a b) ∣ c
  have hg := fgcd_pos (a := a) hb
  obtain ⟨a', ha'⟩ := fgcd_dvd_left a b
  have e := cof_eq hb (a := a)
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  have hb'pos : 0 < cof b (fgcd a b) := cof_pos hb hg (fgcd_dvd_right a b)
  have hgm := gcd_mul_left hg hb'pos (j := a')
  generalize hG : fgcd a b = g at ha' e hgm hg hb'pos
  generalize hC : cof b g = b' at e hgm hb'pos ⊢
  -- gcd(a', b') = 1
  have h3 : fgcd (g * a') (g * b') = g := by rw [← ha', e]; exact hG
  have h1' : fgcd a' b' = 1 := by
    have := hgm.symm.trans h3
    exact LibBurnside.nat_cancel hg _ _ (by rw [show fgcd a' b' * g = g * fgcd a' b' by lib_nat, this]; lib_nat)
  have hcop : ∀ d, d ∣ b' → d ∣ a' → d = 1 := fun d d1 d2 => by
    have := dvd_fgcd d2 d1; rw [h1'] at this; exact dvd_one' this
  -- b' ∣ a' x
  have hb'x : b' ∣ x * a' := by
    refine ⟨y, LibBurnside.nat_cancel hg _ _ ?_⟩
    calc x * a' * g = a * x := by rw [ha']; lib_nat
      _ = c := hx.symm
      _ = b * y := hy
      _ = b' * y * g := by rw [← e]; lib_nat
  obtain ⟨t, ht⟩ := gauss hcop hb'x
  exact ⟨t, by rw [hx, ht]; lib_nat⟩

end LibLcm

#print axioms LibLcm.dvd_lcm_right
#print axioms LibLcm.gcd_mul_lcm
#print axioms LibLcm.lcm_dvd

#print axioms LibLcm.cof_eq
#print axioms LibLcm.dvd_lcm_left
