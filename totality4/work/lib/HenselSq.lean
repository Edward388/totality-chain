/-
  lib/HenselSq.lean — T46 shared library, cycle 118: Hensel lifting of square roots (lifting solutions of x² ≡ a mod pᵏ).

  Given integers p, a, x₀, and an inverse u of 2x₀ mod p (p ∣ 2x₀u − 1; computed and passed in):
    lift_step        p^(k+1) ∣ x² − a, p ∣ x − x₀ ⇒ x' = x − c u p^(k+1) (x² − a = p^(k+1) c) satisfies p^(k+2) ∣ x'² − a, p ∣ x' − x₀
    hensel_sq        p ∣ x₀² − a ⇒ for all k, ∃ x, p^(k+1) ∣ x² − a ∧ p ∣ x − x₀
  No primality needed (the inverse u does that job). (Local solvability for agent2 BSD: at odd primes, a solution mod p ⇒ a p-adic solution.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Gcd
import lib.IntRing

namespace LibHensel
open LibInt LibGcd

def pp (p : Int) (k : Nat) : Int := LibRing.pw intR p k

theorem idv_mul_r {d y : Int} (h : IDv d y) (z : Int) : IDv d (y * z) := by
  obtain ⟨c, rfl⟩ := h; exact ⟨c * z, by lib_int⟩

/-- **One step.** -/
theorem lift_step (p a x0 u : Int) (hu : IDv p (2 * x0 * u - 1)) (k : Nat) (x : Int)
    (hx : IDv (pp p (k + 1)) (x * x - a)) (hx0 : IDv p (x - x0)) :
    ∃ x', IDv (pp p (k + 2)) (x' * x' - a) ∧ IDv p (x' - x0) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨e, he⟩ := hx0
  obtain ⟨f, hf⟩ := hu
  -- P = Q p, Q = p^k
  have hP : pp p (k + 1) = pp p k * p := rfl
  have hP2 : pp p (k + 2) = pp p k * p * p := rfl
  rw [hP] at hc
  generalize pp p k = Q at hc hP hP2 ⊢
  rw [hP2]
  have hx' : x = x0 + p * e := by
    calc x = (x - x0) + x0 := by lib_int
      _ = p * e + x0 := by rw [he]
      _ = x0 + p * e := by lib_int
  have hu' : 2 * x0 * u = 1 + p * f := by
    calc 2 * x0 * u = (2 * x0 * u - 1) + 1 := by lib_int
      _ = p * f + 1 := by rw [hf]
      _ = 1 + p * f := by lib_int
  have hxx : x * x = a + Q * p * c := by
    calc x * x = (x * x - a) + a := by lib_int
      _ = Q * p * c + a := by rw [hc]
      _ = a + Q * p * c := by lib_int
  refine ⟨x - c * u * (Q * p), ⟨-(c * f) - 2 * e * u * c + c * c * u * u * Q, ?_⟩, ⟨e - c * u * Q, ?_⟩⟩
  · calc (x - c * u * (Q * p)) * (x - c * u * (Q * p)) - a
        = (x * x) - a - 2 * c * u * Q * p * x + c * c * u * u * Q * Q * p * p := by lib_int
      _ = (a + Q * p * c) - a - 2 * c * u * Q * p * (x0 + p * e) + c * c * u * u * Q * Q * p * p := by rw [hxx, hx']
      _ = Q * p * c - c * Q * p * (2 * x0 * u) - 2 * c * u * Q * p * p * e + c * c * u * u * Q * Q * p * p := by lib_int
      _ = Q * p * c - c * Q * p * (1 + p * f) - 2 * c * u * Q * p * p * e + c * c * u * u * Q * Q * p * p := by rw [hu']
      _ = Q * p * p * (-(c * f) - 2 * e * u * c + c * c * u * u * Q) := by lib_int
  · calc x - c * u * (Q * p) - x0 = (x - x0) - c * u * Q * p := by lib_int
      _ = p * e - c * u * Q * p := by rw [he]
      _ = p * (e - c * u * Q) := by lib_int

/-- **Hensel lifting.** -/
theorem hensel_sq (p a x0 u : Int) (hu : IDv p (2 * x0 * u - 1)) (h0 : IDv p (x0 * x0 - a)) :
    ∀ k, ∃ x, IDv (pp p (k + 1)) (x * x - a) ∧ IDv p (x - x0)
  | 0 => ⟨x0, by
      obtain ⟨c, hc⟩ := h0
      exact ⟨c, by rw [hc]; show p * c = 1 * p * c; lib_int⟩, ⟨0, by lib_int⟩⟩
  | k + 1 => by
    obtain ⟨x, h1, h2⟩ := hensel_sq p a x0 u hu h0 k
    exact lift_step p a x0 u hu k x h1 h2

end LibHensel

#print axioms LibHensel.lift_step
#print axioms LibHensel.hensel_sq

#print axioms LibHensel.idv_mul_r
