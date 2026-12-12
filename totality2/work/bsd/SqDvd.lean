/-
  bsd/SqDvd.lean — T39 (goal G289e-2): square divisibility,
    sq_eq_zero       y·y = 0 ⇒ y = 0,
    dvd_of_sq_dvd    d·d ∣ y·y ⇒ d ∣ y,
  so with d = gcd(A, B) and A·B = y², d ∣ y and (A/d)·(B/d) = (y/d)² (then CoprimeSq.coprime_sq).
  Lean 4 core plus bsd/CoprimeSq, lib/Gcd, lib/Burnside, lib/Semi.
-/
import bsd.CoprimeSq

namespace SqDvd
open LibGcd LibBurnside CoprimeSq

theorem sq_eq_zero : ∀ y : Nat, y * y = 0 → y = 0
  | 0, _ => rfl
  | y + 1, h => by
    rw [show (y + 1) * (y + 1) = (y * y + y + y) + 1 by lib_nat] at h
    exact Nat.noConfusion h

/-- **d² ∣ y² ⇒ d ∣ y** -/
theorem dvd_of_sq_dvd (d y : Nat) (h : d * d ∣ y * y) : d ∣ y := by
  cases d with
  | zero =>
    obtain ⟨k, hk⟩ := h
    have hk' : y * y = 0 := by rw [hk]; lib_nat
    rw [sq_eq_zero y hk']
    exact dvd_zero' 0
  | succ d' =>
    obtain ⟨g, ⟨d1, hd1⟩, ⟨y1, hy1⟩, hgmax, _⟩ := bezout (d' + 1) y
    have hg : 0 < g := pos_of_eq_mul hd1
    have hcz : ∀ e, e ∣ d1 → e ∣ y1 → e = 1 := fun e ⟨k, hk⟩ ⟨m, hm⟩ => by
      have h1 : g * e ∣ d' + 1 := ⟨k, by rw [hd1, hk]; lib_nat⟩
      have h2 : g * e ∣ y := ⟨m, by rw [hy1, hm]; lib_nat⟩
      obtain ⟨q, hq⟩ := hgmax (g * e) h1 h2
      have e' : 1 * g = (e * q) * g := by rw [show (e * q) * g = g * e * q by lib_nat, ← hq]; lib_nat
      exact dvd_one' ⟨q, nat_cancel hg 1 (e * q) e'⟩
    obtain ⟨k, hk⟩ := h
    -- y1·y1 = d1·d1·k
    have e1 : (y1 * y1) * (g * g) = (d1 * d1 * k) * (g * g) := by
      have := hk
      rw [hd1, hy1] at this
      rw [show y1 * y1 * (g * g) = g * y1 * (g * y1) by lib_nat, this]; lib_nat
    have hgg : 0 < g * g := by
      cases g with
      | zero => exact absurd hg (Nat.lt_irrefl 0)
      | succ g' => exact Nat.succ_pos _
    have e2 := nat_cancel hgg _ _ e1
    have hdiv : d1 ∣ y1 * y1 := ⟨d1 * k, by rw [e2]; lib_nat⟩
    have hd1y : d1 ∣ y1 := gauss hcz hdiv
    have one := hcz d1 ⟨1, by lib_nat⟩ hd1y
    exact ⟨y1, by rw [hy1, hd1, one]; lib_nat⟩

end SqDvd

#print axioms SqDvd.sq_eq_zero
#print axioms SqDvd.dvd_of_sq_dvd
