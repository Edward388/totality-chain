/-
  lib/ResNorm.lean — T46 shared library (G2418, G2419 first half, for agent1 T48 (normalization of Hecke characters)):
  the residue map ρ(x, y) = x + 2Ky : O = ℤ[θ] → ℤ/d (d = 4K − 1, θ ↦ 2K; cf. lib/CMNormHom.res_mul_d, lib/CMConj).
    res_norm      N(x, y) − ρ(x, y)² = −d·(xy + Ky²)          (so N ≡ ρ² mod d)
    res_mul'      ρ(αβ) − ρ(α)ρ(β) = −d·K a₂b₂               (pair form, lib/PowCover.mul)
    res_neg       ρ(−β) = −ρ(β)
    res_split     d > 1, N π = p prime, p ≠ d ⇒ d ∤ ρ(π)
    not_both      −1 not a square mod d (d prime), d ∤ z ⇒ z and −z are not both squares mod d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PowCover
import lib.SqrtOfRep

namespace LibResNorm
open LibInt LibGcd LibNormPiA LibNormCS LibPiDvd LibPowCover LibSqrtOfRep

def rho (K : Int) (a : Int × Int) : Int := a.1 + 2 * K * a.2

theorem res_norm (K x y : Int) : N K x y - rho K (x, y) * rho K (x, y) = -(4 * K - 1) * (x * y + K * (y * y)) := by
  show N K x y - (x + 2 * K * y) * (x + 2 * K * y) = _
  unfold N; lib_int

theorem res_mul' (K : Int) : ∀ a b : Int × Int, rho K (mul K a b) - rho K a * rho K b = -(4 * K - 1) * (K * (a.2 * b.2))
  | (a1, a2), (b1, b2) => by
    show (mulA K a1 a2 b1 b2 + 2 * K * mulB K a1 a2 b1 b2) - (a1 + 2 * K * a2) * (b1 + 2 * K * b2) = -(4 * K - 1) * (K * (a2 * b2))
    unfold mulA mulB; lib_int

theorem res_neg (K : Int) : ∀ a : Int × Int, rho K (neg a) = -rho K a
  | (a1, a2) => by show -a1 + 2 * K * -a2 = -(a1 + 2 * K * a2); lib_int

/-- **A split prime element has a unit residue.** -/
theorem res_split {d p : Nat} (hd1 : 1 < d) (hP : ∀ e, e ∣ p → e = 1 ∨ e = p)
    (hpd : p ≠ d) (K : Int) (hK : 4 * K - 1 = (d : Int)) (π : Int × Int) (hπ : Nm K π = (p : Int)) :
    ¬ IDv (d : Int) (rho K π) := fun h => by
  obtain ⟨x, y⟩ := π
  have hsq : IDv (d : Int) (rho K (x, y) * rho K (x, y)) := by
    obtain ⟨c, hc⟩ := h
    exact ⟨c * rho K (x, y), by rw [hc]; lib_int⟩
  have hN : IDv (d : Int) (N K x y) := by
    obtain ⟨c, hc⟩ := hsq
    refine ⟨c - (x * y + K * (y * y)), ?_⟩
    have e := res_norm K x y
    have e2 : N K x y = rho K (x, y) * rho K (x, y) - (4 * K - 1) * (x * y + K * (y * y)) := by
      calc N K x y = (N K x y - rho K (x, y) * rho K (x, y)) + rho K (x, y) * rho K (x, y) := by lib_int
        _ = -(4 * K - 1) * (x * y + K * (y * y)) + rho K (x, y) * rho K (x, y) := by rw [e]
        _ = _ := by lib_int
    rw [e2, hc, hK]; lib_int
  have hN' : IDv (d : Int) (p : Int) := by
    have : N K x y = (p : Int) := hπ
    rw [this] at hN; exact hN
  have hdp : d ∣ p := idv_natAbs hN'
  cases hP d hdp with
  | inl e => rw [e] at hd1; exact absurd hd1 (by decide)
  | inr e => exact hpd e.symm

/-- **z and −z are not both squares** mod a prime d for which −1 is not a square. -/
theorem not_both {d : Nat} (hD : ∀ e, e ∣ d → e = 1 ∨ e = d) (hno : ¬ ∃ s : Int, IDv (d : Int) (s * s + 1))
    (z : Int) (hz : ¬ IDv (d : Int) z) (a b : Int) (ha : IDv (d : Int) (a * a - z)) (hb : IDv (d : Int) (b * b + z)) : False := by
  obtain ⟨w, c, hc⟩ := inv_mod hD hz
  obtain ⟨e1, he1⟩ := ha
  obtain ⟨e2, he2⟩ := hb
  apply hno
  refine ⟨a * b * w, c * (1 + z * w) + ((-z) * e1 * (w * w) + z * e2 * (w * w) + (d : Int) * e1 * e2 * (w * w)), ?_⟩
  -- (abw)² + 1 = a²b²w² + 1, a² = z + d e1, b² = −z + d e2
  have ea : a * a = z + (d : Int) * e1 := by rw [← he1]; lib_int
  have eb : b * b = -z + (d : Int) * e2 := by rw [← he2]; lib_int
  have e : a * b * w * (a * b * w) + 1 = (a * a) * (b * b) * (w * w) + 1 := by lib_int
  rw [e, ea, eb]
  have e3 : (z + (d : Int) * e1) * (-z + (d : Int) * e2) * (w * w) + 1
      = (1 - z * w) * (1 + z * w) + (d : Int) * ((-z) * e1 * (w * w) + z * e2 * (w * w) + (d : Int) * e1 * e2 * (w * w)) := by lib_int
  rw [e3, hc]; lib_int

end LibResNorm

#print axioms LibResNorm.res_norm
#print axioms LibResNorm.res_mul'
#print axioms LibResNorm.res_neg
#print axioms LibResNorm.res_split
#print axioms LibResNorm.not_both
