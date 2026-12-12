/-
  lib/CoprimeSqL.lean — T46 shared library (G2117): copy of agent2 bsd/CoprimeSq.lean (T39, G289e-1), namespace LibCoprimeSq: if two coprime natural numbers multiply to a square, each is a square.
    coprime_dvd_sq   gcd(a, z) = 1 and a ∣ z·z·r ⇒ a ∣ r,
    coprime_sq       gcd(a, b) = 1 and a·b = z·z ⇒ a = u·u for some u.
  Used in the second 2-descent on the coverings of E_42486 (G289e): coprime parts of c·G1·G2 = y² are squares.
  Lean 4 core plus lib/Gcd (bezout, gauss), lib/Burnside (nat_cancel), lib/Semi (lib_nat).
-/
import lib.Gcd
import lib.Burnside
import lib.Semi

namespace LibCoprimeSq
open LibGcd LibBurnside

/-- d ∣ a, gcd(a, z) = 1, d ∣ z·z ⇒ d = 1 -/
theorem coprime_sq_right {a z : Nat} (hc : ∀ d, d ∣ a → d ∣ z → d = 1) :
    ∀ d, d ∣ a → d ∣ z * z → d = 1 := fun d hda hdzz => by
  have hdz : ∀ e, e ∣ d → e ∣ z → e = 1 := fun e hed hez => hc e (dvd_trans' hed hda) hez
  have hdz' : d ∣ z := gauss hdz hdzz
  exact hc d hda hdz'

theorem pos_of_eq_mul {n g k : Nat} (h : n + 1 = g * k) : 0 < g := by
  cases g with
  | zero => rw [FTAChain.nzero_mul] at h; exact Nat.noConfusion h
  | succ g => exact Nat.succ_pos g

/-- **coprime factors of a square are squares** -/
theorem coprime_sq (a b z : Nat) (hc : ∀ d, d ∣ a → d ∣ b → d = 1) (h : a * b = z * z) : ∃ u, a = u * u := by
  cases a with
  | zero => exact ⟨0, rfl⟩
  | succ a' =>
    obtain ⟨g, ⟨a1, ha1⟩, ⟨z1, hz1⟩, hgmax, _⟩ := bezout (a' + 1) z
    have hg : 0 < g := pos_of_eq_mul ha1
    have ha1p : 0 < a1 := pos_of_eq_mul (show a' + 1 = a1 * g by rw [ha1]; lib_nat)
    -- gcd(a1, z1) = 1
    have hcz : ∀ d, d ∣ a1 → d ∣ z1 → d = 1 := fun d ⟨k, hk⟩ ⟨m, hm⟩ => by
      have h1 : g * d ∣ a' + 1 := ⟨k, by rw [ha1, hk]; lib_nat⟩
      have h2 : g * d ∣ z := ⟨m, by rw [hz1, hm]; lib_nat⟩
      obtain ⟨q, hq⟩ := hgmax (g * d) h1 h2
      have e : 1 * g = (d * q) * g := by rw [show (d * q) * g = g * d * q by lib_nat, ← hq]; lib_nat
      exact dvd_one' ⟨q, nat_cancel hg 1 (d * q) e⟩
    -- a1·b = g·(z1·z1)
    have hab : a1 * b * g = (g * (z1 * z1)) * g := by
      have := h
      rw [ha1, hz1] at this
      rw [show a1 * b * g = g * a1 * b by lib_nat, this]; lib_nat
    have hab' := nat_cancel hg _ _ hab
    -- a1 ∣ g
    have hdiv : a1 ∣ g * (z1 * z1) := ⟨b, hab'.symm⟩
    obtain ⟨g1, hg1⟩ := gauss (coprime_sq_right hcz) hdiv
    -- b = g1·(z1·z1)
    have hb : b * a1 = (g1 * (z1 * z1)) * a1 := by
      rw [show b * a1 = a1 * b by lib_nat, hab', hg1]; lib_nat
    have hb' := nat_cancel ha1p _ _ hb
    -- g1 divides a and b
    have hg1a : g1 ∣ a' + 1 := ⟨a1 * a1, by rw [ha1, hg1]; lib_nat⟩
    have hg1b : g1 ∣ b := ⟨z1 * z1, hb'⟩
    have e1 := hc g1 hg1a hg1b
    exact ⟨a1, by rw [ha1, hg1, e1]; lib_nat⟩

end LibCoprimeSq

#print axioms LibCoprimeSq.coprime_sq_right
#print axioms LibCoprimeSq.pos_of_eq_mul
#print axioms LibCoprimeSq.coprime_sq
