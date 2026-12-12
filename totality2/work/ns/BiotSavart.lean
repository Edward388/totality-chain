/-
  ns/BiotSavart.lean — T37 cycle 91: the Fourier Biot–Savart identities.

  Lean 4 core plus ns/Commutator (d3, coordinates) and lib/RingTac. For a Fourier mode û at wave vector k
  with k·û = 0 (incompressibility), ω̂ = k × û:
      |k × û|² + (k·û)² = |k|²|û|²       (Lagrange)          lagrange_c
      |ω̂|² = |k|²|û|²                     (k·û = 0)            vort_norm
  and on the integer lattice (|k|² ≥ 1, i.e. |k|² = 1 + s with s ≥ 0), |ω̂|² ≥ |û|²: enstrophy ≥ energy
  mode by mode (Poincaré on the torus)                                                    poincare_mode
-/
import ns.Commutator

namespace BiotSavart
open DetChain NSChain LibRing Commutator

section Ring
variable {R : Type} (K : CRing R)

def cx (_k1 k2 k3 _u1 u2 u3 : R) : R := sub K (K.mul k2 u3) (K.mul k3 u2)
def cy (k1 _k2 k3 u1 _u2 u3 : R) : R := sub K (K.mul k3 u1) (K.mul k1 u3)
def cz (k1 k2 _k3 u1 u2 _u3 : R) : R := sub K (K.mul k1 u2) (K.mul k2 u1)

theorem lagrange_c (k1 k2 k3 u1 u2 u3 : R) :
    K.add (d3 K (cx K k1 k2 k3 u1 u2 u3) (cy K k1 k2 k3 u1 u2 u3) (cz K k1 k2 k3 u1 u2 u3)
              (cx K k1 k2 k3 u1 u2 u3) (cy K k1 k2 k3 u1 u2 u3) (cz K k1 k2 k3 u1 u2 u3))
      (K.mul (d3 K k1 k2 k3 u1 u2 u3) (d3 K k1 k2 k3 u1 u2 u3))
      = K.mul (d3 K k1 k2 k3 k1 k2 k3) (d3 K u1 u2 u3 u1 u2 u3) := by
  unfold d3 cx cy cz; lib_ring

/-- **|ω̂|² = |k|²|û|²** for divergence-free û. -/
theorem vort_norm (k1 k2 k3 u1 u2 u3 : R) (div : d3 K k1 k2 k3 u1 u2 u3 = K.zero) :
    d3 K (cx K k1 k2 k3 u1 u2 u3) (cy K k1 k2 k3 u1 u2 u3) (cz K k1 k2 k3 u1 u2 u3)
        (cx K k1 k2 k3 u1 u2 u3) (cy K k1 k2 k3 u1 u2 u3) (cz K k1 k2 k3 u1 u2 u3)
      = K.mul (d3 K k1 k2 k3 k1 k2 k3) (d3 K u1 u2 u3 u1 u2 u3) := by
  have l := lagrange_c K k1 k2 k3 u1 u2 u3
  rw [div] at l
  rw [← l]; lib_ring

/-- **Poincaré, one mode**: |k|² = 1 + s, s ≥ 0 ⇒ |û|² ≤ |ω̂|². -/
theorem poincare_mode (P : Cone K) (k1 k2 k3 u1 u2 u3 s : R) (hs : P.nn s)
    (hk : d3 K k1 k2 k3 k1 k2 k3 = K.add K.one s) (div : d3 K k1 k2 k3 u1 u2 u3 = K.zero) :
    Le K P (d3 K u1 u2 u3 u1 u2 u3)
      (d3 K (cx K k1 k2 k3 u1 u2 u3) (cy K k1 k2 k3 u1 u2 u3) (cz K k1 k2 k3 u1 u2 u3)
        (cx K k1 k2 k3 u1 u2 u3) (cy K k1 k2 k3 u1 u2 u3) (cz K k1 k2 k3 u1 u2 u3)) := by
  rw [vort_norm K k1 k2 k3 u1 u2 u3 div, hk]
  exact ⟨K.mul s (d3 K u1 u2 u3 u1 u2 u3), P.nn_mul _ _ hs (d3_nn K P _ _ _), by lib_ring⟩

end Ring

end BiotSavart

#print axioms BiotSavart.lagrange_c
#print axioms BiotSavart.vort_norm
#print axioms BiotSavart.poincare_mode
