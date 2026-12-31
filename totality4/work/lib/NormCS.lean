/-
  lib/NormCS.lean — T46 shared library (G2328, G2329, for agent1 T51/G4 (Hermitian forms over ℤ[(1+√−d)/2]) and T48):
  with N(a, b) = a² + ab + K b² (the norm of a + bθ, θ² = θ − K, d = 4K − 1) and its polarization
  B((a, b), (c, d)) = 2ac + ad + bc + 2K bd (so N(α + β) = Nα + Nβ + B(α, β)):
    polar         N(a + c, b + d) = N(a, b) + N(c, d) + B
    cs_identity   4·N(a,b)·N(c,d) − B² = (4K − 1)·(ad − bc)²     (exact Cauchy–Schwarz)
    no_prime_norm p prime, p < K ⇒ N(x, y) ≠ p   (lib/NormSmall: y = 0, x² = p, impossible)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormSmall

namespace LibNormCS
open LibInt LibNormPiA LibNormSmall

def N (K a b : Int) : Int := a * a + a * b + K * (b * b)
def B (K a b c d : Int) : Int := 2 * (a * c) + a * d + b * c + 2 * K * (b * d)

theorem polar (K a b c d : Int) : N K (a + c) (b + d) = N K a b + N K c d + B K a b c d := by
  unfold N B; lib_int

/-- **Exact Cauchy–Schwarz** for the norm form. -/
theorem cs_identity (K a b c d : Int) :
    4 * N K a b * N K c d - B K a b c d * B K a b c d = (4 * K - 1) * ((a * d - b * c) * (a * d - b * c)) := by
  unfold N B; lib_int

theorem nat_sq_prime {p : Nat} (hP : LibPrimePow.Prime p) : ∀ X : Nat, X * X = p → False := fun X h => by
  have hd : X ∣ p := ⟨X, h.symm⟩
  cases hP.2 X hd with
  | inl h1 =>
    rw [h1] at h
    have h' : p = 1 := h.symm
    exact Nat.lt_irrefl 1 (by have := hP.1; rw [h'] at this; exact this)
  | inr h2 =>
    rw [h2] at h
    -- p * p = p with p ≥ 2
    obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := by
      cases p with
      | zero => exact absurd hP.1 (by decide)
      | succ p => cases p with
        | zero => exact absurd hP.1 (by decide)
        | succ q => exact ⟨q, rfl⟩
    rw [hq] at h
    have : (q + 2) + 1 ≤ (q + 2) * (q + 2) := by lib_nat_le
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (q + 2)) (Nat.le_trans this (Nat.le_of_eq h)))

/-- **A prime p < K is not a norm.** -/
theorem no_prime_norm {p : Nat} (hP : LibPrimePow.Prime p) (k : Nat) (x y : Int) :
    N ((p + 1 + k : Nat) : Int) x y ≠ (p : Int) := fun h => by
  have ⟨_, hx⟩ := norm_small p k x y h
  rw [sq_natAbs x] at hx
  exact nat_sq_prime hP _ (Int.ofNat.inj hx)

end LibNormCS

#print axioms LibNormCS.polar
#print axioms LibNormCS.cs_identity
#print axioms LibNormCS.no_prime_norm

#print axioms LibNormCS.nat_sq_prime
