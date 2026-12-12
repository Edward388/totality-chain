/-
  lib/ConicQuartic.lean — T46 shared library (G2128, for agent2 G289f-4h-7b/8): the 2-covering → quartic map for an
  arbitrary diagonal conic and an arbitrary second diagonal quadric (agent2's form d₁U² − nT² = d₂V²,
  d₁d₂(d₁U² + nT²) = W² is (a, b, c) = (d₁, −n, −d₂), (α, β, δ) = (d₁²d₂, n d₁d₂, 1)).

    to_quartic_gen   Q_{a,b,c}(P₀) = 0, Q_{a,b,c}(u, t, v) = 0, αu² + βt² = δw²,  P' = (u, t, v) − λP₀,  μ = −2B(P₀, (u, t, v))
                     ⇒  δ(μw)² = α φ_u(P')² + β φ_t(P')²
  Lean 4 core only, proofs by hand (LibConicParam.phi_shift, phi_hit, lib_ring), no axioms.
-/
import lib.ConicParam

namespace LibConicQuartic
open DetChain LibRing LibConicParam

variable {R : Type} (K : CRing R)

/-- φ-coordinate of P' = P − λP₀ for the conic (a, b, c) and base point P₀ -/
def phiP (a b c x0 y0 z0 x y z l p0 p : R) : R :=
  phc K (Q K a b c (K.add x (K.mul (K.neg l) x0)) (K.add y (K.mul (K.neg l) y0)) (K.add z (K.mul (K.neg l) z0)))
    (B K a b c x0 y0 z0 (K.add x (K.mul (K.neg l) x0)) (K.add y (K.mul (K.neg l) y0)) (K.add z (K.mul (K.neg l) z0))) p0
    (K.add p (K.mul (K.neg l) p0))

theorem phiP_eq (a b c x0 y0 z0 x y z l p0 p : R) (h0 : Q K a b c x0 y0 z0 = K.zero) (h1 : Q K a b c x y z = K.zero) :
    phiP K a b c x0 y0 z0 x y z l p0 p = K.mul (K.neg (K.add (B K a b c x0 y0 z0 x y z) (B K a b c x0 y0 z0 x y z))) p := by
  unfold phiP
  rw [phi_shift K a b c x0 y0 z0 x y z (K.neg l) p0 p h0]
  exact phi_hit K a b c x0 y0 z0 x y z p0 p h1

/-- **2-covering → quartic, general diagonal form.** -/
theorem to_quartic_gen (a b c al be de x0 y0 z0 u t v w l : R)
    (h0 : Q K a b c x0 y0 z0 = K.zero) (h1 : Q K a b c u t v = K.zero)
    (h2 : K.add (K.mul al (K.mul u u)) (K.mul be (K.mul t t)) = K.mul de (K.mul w w)) :
    K.mul de (K.mul (K.mul (K.neg (K.add (B K a b c x0 y0 z0 u t v) (B K a b c x0 y0 z0 u t v))) w)
        (K.mul (K.neg (K.add (B K a b c x0 y0 z0 u t v) (B K a b c x0 y0 z0 u t v))) w))
      = K.add (K.mul al (K.mul (phiP K a b c x0 y0 z0 u t v l x0 u) (phiP K a b c x0 y0 z0 u t v l x0 u)))
          (K.mul be (K.mul (phiP K a b c x0 y0 z0 u t v l y0 t) (phiP K a b c x0 y0 z0 u t v l y0 t))) := by
  rw [phiP_eq K a b c x0 y0 z0 u t v l x0 u h0 h1, phiP_eq K a b c x0 y0 z0 u t v l y0 t h0 h1]
  generalize K.neg (K.add (B K a b c x0 y0 z0 u t v) (B K a b c x0 y0 z0 u t v)) = m
  have e : K.add (K.mul al (K.mul (K.mul m u) (K.mul m u))) (K.mul be (K.mul (K.mul m t) (K.mul m t)))
      = K.mul (K.mul m m) (K.add (K.mul al (K.mul u u)) (K.mul be (K.mul t t))) := by lib_ring
  rw [e, h2]; lib_ring

end LibConicQuartic

#print axioms LibConicQuartic.phiP_eq
#print axioms LibConicQuartic.to_quartic_gen
