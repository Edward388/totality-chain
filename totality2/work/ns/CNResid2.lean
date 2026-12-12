/-
  ns/CNResid2.lean — T37 goal NS-CN1 (piece -b): the energy of an approximate Crank–Nicolson step, in totals.
  From ns/CNResid: E′ ≤ E + X (cn_le_e, X the residual pairing Σ w (s · e)), 2cX ≤ c²S + Q (young3 summed,
  S = Σ w|s|², Q = Σ w|e|²), and S ≤ 2E′ + 2E (parallelogram):
    energy_tot   2c·E′ ≤ 2c·E + c²(2E′ + 2E) + Q
    par3         |a′ + a|² + |a′ − a|² = 2|a′|² + 2|a|²,  so |s|² ≤ 2|a′|² + 2|a|²  (par_le)
  With c small the E′ terms are absorbed: the energy grows by at most O(c)·E + Q/(2c) per step, so residuals with
  summable Q keep the energy of the whole run bounded.
  Lean 4 core plus ns/CNResid. Proofs by hand.
-/
import ns.CNResid

namespace CNResid2
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce Planar3D
  LerayProj LerayProj2 PlanarCN CNResid

section Ring
variable {R : Type} (K : CRing R)

/-- **One-step energy bound in totals.** -/
theorem energy_tot (P : Cone K) (c E E' X S Q : R) (hc : P.nn c)
    (h1 : Le K P E' (K.add E X))
    (h2 : Le K P (K.mul (K.add c c) X) (K.add (K.mul (K.mul c c) S) Q))
    (h3 : Le K P S (K.add (K.add E' E') (K.add E E))) :
    Le K P (K.mul (K.add c c) E')
      (K.add (K.add (K.mul (K.add c c) E) (K.mul (K.mul c c) (K.add (K.add E' E') (K.add E E)))) Q) := by
  obtain ⟨d1, n1, e1⟩ := h1
  obtain ⟨d2, n2, e2⟩ := h2
  obtain ⟨d3, n3, e3⟩ := h3
  refine ⟨K.add (K.add (K.mul (K.add c c) d1) d2) (K.mul (K.mul c c) d3),
    P.nn_add _ _ (P.nn_add _ _ (P.nn_mul _ _ (P.nn_add _ _ hc hc) n1) n2) (P.nn_mul _ _ (P.nn_mul _ _ hc hc) n3), ?_⟩
  have hQ : Q = K.add (K.add (K.mul (K.add c c) X) d2) (K.neg (K.mul (K.mul c c) S)) := by
    rw [e2]; lib_ring
  have hS : S = K.add (K.add (K.add E' E') (K.add E E)) (K.neg d3) := by
    rw [← e3]; lib_ring
  have hE : E = K.add (K.add E' d1) (K.neg X) := by
    rw [e1]; lib_ring
  rw [hQ, hS, hE]
  lib_ring

/-- a′ − a, componentwise. -/
def sub3 (a' a : V3 R) : V3 R := ⟨K.add a'.x (K.neg a.x), K.add a'.y (K.neg a.y), K.add a'.z (K.neg a.z)⟩

theorem par3 (a' a : V3 R) :
    K.add (dot3 K (add3 K a' a) (add3 K a' a)) (dot3 K (sub3 K a' a) (sub3 K a' a))
      = K.add (K.add (dot3 K a' a') (dot3 K a' a')) (K.add (dot3 K a a) (dot3 K a a)) := by
  show K.add (K.add (K.add (K.mul (K.add a'.x a.x) (K.add a'.x a.x)) (K.mul (K.add a'.y a.y) (K.add a'.y a.y)))
        (K.mul (K.add a'.z a.z) (K.add a'.z a.z)))
      (K.add (K.add (K.mul (K.add a'.x (K.neg a.x)) (K.add a'.x (K.neg a.x)))
        (K.mul (K.add a'.y (K.neg a.y)) (K.add a'.y (K.neg a.y))))
        (K.mul (K.add a'.z (K.neg a.z)) (K.add a'.z (K.neg a.z))))
    = K.add (K.add (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z))
        (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z)))
      (K.add (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z))
        (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z)))
  generalize a'.x = p
  generalize a'.y = q
  generalize a'.z = r
  generalize a.x = u
  generalize a.y = v
  generalize a.z = w
  lib_ring

/-- |a′ + a|² ≤ 2|a′|² + 2|a|². -/
theorem par_le (P : Cone K) (a' a : V3 R) :
    Le K P (dot3 K (add3 K a' a) (add3 K a' a))
      (K.add (K.add (dot3 K a' a') (dot3 K a' a')) (K.add (dot3 K a a) (dot3 K a a))) :=
  ⟨_, d3nn K P _, par3 K a' a⟩

end Ring
end CNResid2

#print axioms CNResid2.energy_tot
#print axioms CNResid2.sub3
#print axioms CNResid2.par3
#print axioms CNResid2.par_le
