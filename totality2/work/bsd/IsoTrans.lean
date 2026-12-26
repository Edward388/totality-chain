/-
  bsd/IsoTrans.lean — BSD goal T39F-E4-6a (composition of integral changes of variables): Open.BSDF.IsoZ is
  transitive. If E1 is obtained from E by (u, r, s, t) and E2 from E1 by (v, r2, s2, t2), then E2 is obtained from E by
      (u v, r + u^2 r2, s + u s2, t + u^3 t2 + s u^2 r2)                     (iso_trans)
  through the scaling identity u^k expr_k(b, r2, s2, t2) = expr_k(u^i b_i, u^2 r2, u s2, u^3 t2) (stepA1..6) and the
  group law expr_k(expr(a, r, s, t), rho, sigma, tau) = expr_k(a, r + rho, s + sigma, t + tau + s rho) (comp1..6).
  Lean 4 core plus stmt/T39FullR. Proofs by hand (lib_int).
-/
import stmt.T39FullR
import bsd.DiscIso

namespace IsoTrans
open Open.BSDF LibInt

theorem comp1 (a1 a2 a3 a4 a6 r s t _ρ σ _τ B1 B2 B3 B4 B6 : Int)
    (h1 : B1 = a1 + 2 * s) (_h2 : B2 = a2 - s * a1 + 3 * r - s * s)
    (_h3 : B3 = a3 + r * a1 + 2 * t)
    (_h4 : B4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t)
    (_h6 : B6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1) :
    B1 + 2 * σ = a1 + 2 * (s + σ) := by
  subst h1
  lib_int

theorem comp2 (a1 a2 a3 a4 a6 r s t ρ σ _τ B1 B2 B3 B4 B6 : Int)
    (h1 : B1 = a1 + 2 * s) (h2 : B2 = a2 - s * a1 + 3 * r - s * s)
    (_h3 : B3 = a3 + r * a1 + 2 * t)
    (_h4 : B4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t)
    (_h6 : B6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1) :
    B2 - σ * B1 + 3 * ρ - σ * σ = a2 - (s + σ) * a1 + 3 * (r + ρ) - (s + σ) * (s + σ) := by
  subst h1 h2
  lib_int

theorem comp3 (a1 a2 a3 a4 a6 r s t ρ _σ τ B1 B2 B3 B4 B6 : Int)
    (h1 : B1 = a1 + 2 * s) (_h2 : B2 = a2 - s * a1 + 3 * r - s * s)
    (h3 : B3 = a3 + r * a1 + 2 * t)
    (_h4 : B4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t)
    (_h6 : B6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1) :
    B3 + ρ * B1 + 2 * τ = a3 + (r + ρ) * a1 + 2 * (t + τ + s * ρ) := by
  subst h1 h3
  lib_int

theorem comp4 (a1 a2 a3 a4 a6 r s t ρ σ τ B1 B2 B3 B4 B6 : Int)
    (h1 : B1 = a1 + 2 * s) (h2 : B2 = a2 - s * a1 + 3 * r - s * s)
    (h3 : B3 = a3 + r * a1 + 2 * t)
    (h4 : B4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t)
    (_h6 : B6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1) :
    B4 - σ * B3 + 2 * ρ * B2 - (τ + ρ * σ) * B1 + 3 * ρ * ρ - 2 * σ * τ = a4 - (s + σ) * a3 + 2 * (r + ρ) * a2 - ((t + τ + s * ρ) + (r + ρ) * (s + σ)) * a1 + 3 * (r + ρ) * (r + ρ) - 2 * (s + σ) * (t + τ + s * ρ) := by
  subst h1 h2 h3 h4
  lib_int

theorem comp6 (a1 a2 a3 a4 a6 r s t ρ _σ τ B1 B2 B3 B4 B6 : Int)
    (h1 : B1 = a1 + 2 * s) (h2 : B2 = a2 - s * a1 + 3 * r - s * s)
    (h3 : B3 = a3 + r * a1 + 2 * t)
    (h4 : B4 = a4 - s * a3 + 2 * r * a2 - (t + r * s) * a1 + 3 * r * r - 2 * s * t)
    (h6 : B6 = a6 + r * a4 + r * r * a2 + r * r * r - t * a3 - t * t - r * t * a1) :
    B6 + ρ * B4 + ρ * ρ * B2 + ρ * ρ * ρ - τ * B3 - τ * τ - ρ * τ * B1 = a6 + (r + ρ) * a4 + (r + ρ) * (r + ρ) * a2 + (r + ρ) * (r + ρ) * (r + ρ) - (t + τ + s * ρ) * a3 - (t + τ + s * ρ) * (t + τ + s * ρ) - (r + ρ) * (t + τ + s * ρ) * a1 := by
  subst h1 h2 h3 h4 h6
  lib_int

theorem stepA1 (E1 E2 : WCurve) (u v _r2 s2 _t2 : Int) (h : v * E2.a1 = E1.a1 + 2 * s2) :
    (u * v) * E2.a1 = (u * E1.a1) + 2 * (u * s2) := by
  have e : (u * v) * E2.a1 = u * (v * E2.a1) := by lib_int
  rw [e, h]
  lib_int

theorem stepA2 (E1 E2 : WCurve) (u v r2 s2 _t2 : Int) (h : v * v * E2.a2 = E1.a2 - s2 * E1.a1 + 3 * r2 - s2 * s2) :
    (u * v) * (u * v) * E2.a2 = (u * u * E1.a2) - (u * s2) * (u * E1.a1) + 3 * (u * u * r2) - (u * s2) * (u * s2) := by
  have e : (u * v) * (u * v) * E2.a2 = u * u * (v * v * E2.a2) := by lib_int
  rw [e, h]
  lib_int

theorem stepA3 (E1 E2 : WCurve) (u v r2 _s2 t2 : Int) (h : v * v * v * E2.a3 = E1.a3 + r2 * E1.a1 + 2 * t2) :
    (u * v) * (u * v) * (u * v) * E2.a3 = (u * u * u * E1.a3) + (u * u * r2) * (u * E1.a1) + 2 * (u * u * u * t2) := by
  have e : (u * v) * (u * v) * (u * v) * E2.a3 = u * u * u * (v * v * v * E2.a3) := by lib_int
  rw [e, h]
  lib_int

theorem stepA4 (E1 E2 : WCurve) (u v r2 s2 t2 : Int) (h : v * v * v * v * E2.a4 = E1.a4 - s2 * E1.a3 + 2 * r2 * E1.a2 - (t2 + r2 * s2) * E1.a1 + 3 * r2 * r2 - 2 * s2 * t2) :
    (u * v) * (u * v) * (u * v) * (u * v) * E2.a4 = (u * u * u * u * E1.a4) - (u * s2) * (u * u * u * E1.a3) + 2 * (u * u * r2) * (u * u * E1.a2) - ((u * u * u * t2) + (u * u * r2) * (u * s2)) * (u * E1.a1) + 3 * (u * u * r2) * (u * u * r2) - 2 * (u * s2) * (u * u * u * t2) := by
  have e : (u * v) * (u * v) * (u * v) * (u * v) * E2.a4 = u * u * u * u * (v * v * v * v * E2.a4) := by lib_int
  rw [e, h]
  lib_int

theorem stepA6 (E1 E2 : WCurve) (u v r2 _s2 t2 : Int) (h : v * v * v * v * v * v * E2.a6 = E1.a6 + r2 * E1.a4 + r2 * r2 * E1.a2 + r2 * r2 * r2 - t2 * E1.a3 - t2 * t2 - r2 * t2 * E1.a1) :
    (u * v) * (u * v) * (u * v) * (u * v) * (u * v) * (u * v) * E2.a6 = (u * u * u * u * u * u * E1.a6) + (u * u * r2) * (u * u * u * u * E1.a4) + (u * u * r2) * (u * u * r2) * (u * u * E1.a2) + (u * u * r2) * (u * u * r2) * (u * u * r2) - (u * u * u * t2) * (u * u * u * E1.a3) - (u * u * u * t2) * (u * u * u * t2) - (u * u * r2) * (u * u * u * t2) * (u * E1.a1) := by
  have e : (u * v) * (u * v) * (u * v) * (u * v) * (u * v) * (u * v) * E2.a6 = u * u * u * u * u * u * (v * v * v * v * v * v * E2.a6) := by lib_int
  rw [e, h]
  lib_int

theorem uv_ne (u v : Int) (hu : u ≠ 0) (hv : v ≠ 0) : u * v ≠ 0 := fun h =>
  (LibInt.int_noZD u v h).elim hu hv

/-- **IsoZ is transitive.** -/
theorem iso_trans (E2 E1 E : WCurve) (h21 : IsoZ E2 E1) (h10 : IsoZ E1 E) : IsoZ E2 E := by
  obtain ⟨v, r2, s2, t2, hv, g1, g2, g3, g4, g6⟩ := h21
  obtain ⟨u, r, s, t, hu, f1, f2, f3, f4, f6⟩ := h10
  have k1 := comp1 E.a1 E.a2 E.a3 E.a4 E.a6 r s t (u * u * r2) (u * s2) (u * u * u * t2) _ _ _ _ _ f1 f2 f3 f4 f6
  have k2 := comp2 E.a1 E.a2 E.a3 E.a4 E.a6 r s t (u * u * r2) (u * s2) (u * u * u * t2) _ _ _ _ _ f1 f2 f3 f4 f6
  have k3 := comp3 E.a1 E.a2 E.a3 E.a4 E.a6 r s t (u * u * r2) (u * s2) (u * u * u * t2) _ _ _ _ _ f1 f2 f3 f4 f6
  have k4 := comp4 E.a1 E.a2 E.a3 E.a4 E.a6 r s t (u * u * r2) (u * s2) (u * u * u * t2) _ _ _ _ _ f1 f2 f3 f4 f6
  have k6 := comp6 E.a1 E.a2 E.a3 E.a4 E.a6 r s t (u * u * r2) (u * s2) (u * u * u * t2) _ _ _ _ _ f1 f2 f3 f4 f6
  exact ⟨u * v, r + u * u * r2, s + u * s2, t + u * u * u * t2 + s * (u * u * r2), uv_ne u v hu hv,
    (stepA1 E1 E2 u v r2 s2 t2 g1).trans k1, (stepA2 E1 E2 u v r2 s2 t2 g2).trans k2,
    (stepA3 E1 E2 u v r2 s2 t2 g3).trans k3, (stepA4 E1 E2 u v r2 s2 t2 g4).trans k4,
    (stepA6 E1 E2 u v r2 s2 t2 g6).trans k6⟩

end IsoTrans

#print axioms IsoTrans.comp1
#print axioms IsoTrans.comp2
#print axioms IsoTrans.comp3
#print axioms IsoTrans.comp4
#print axioms IsoTrans.comp6
#print axioms IsoTrans.stepA1
#print axioms IsoTrans.stepA2
#print axioms IsoTrans.stepA3
#print axioms IsoTrans.stepA4
#print axioms IsoTrans.stepA6
#print axioms IsoTrans.uv_ne
#print axioms IsoTrans.iso_trans
