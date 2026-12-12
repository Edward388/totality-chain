/-
  ns/Leray.lean — T37 cycle 105: the Leray projector in Fourier space.

  Lean 4 core plus ns/Commutator (d3) and lib/RingTac. For a mode k ≠ 0 with κ·|k|² = 1 (κ = 1/|k|²),
      P u = u − κ (k·u) k
    div_free     k · P u = 0
    idem         P (P u) = P u                 (OneMove: reading then placing is idempotent)
    fixes        k · u = 0  ⇒  P u = u          (placing a divergence-free field then reading is the identity)
  Every Galerkin truncation applies P mode by mode, so it keeps fields divergence-free.
-/
import ns.Commutator

namespace Leray
open DetChain LibRing Commutator

section Ring
variable {R : Type} (K : CRing R)

def P1 (κ k1 k2 k3 u1 u2 u3 : R) : R := sub K u1 (K.mul (K.mul κ (d3 K k1 k2 k3 u1 u2 u3)) k1)
def P2 (κ k1 k2 k3 u1 u2 u3 : R) : R := sub K u2 (K.mul (K.mul κ (d3 K k1 k2 k3 u1 u2 u3)) k2)
def P3 (κ k1 k2 k3 u1 u2 u3 : R) : R := sub K u3 (K.mul (K.mul κ (d3 K k1 k2 k3 u1 u2 u3)) k3)

theorem div_free (κ k1 k2 k3 u1 u2 u3 : R) (hκ : K.mul κ (d3 K k1 k2 k3 k1 k2 k3) = K.one) :
    d3 K k1 k2 k3 (P1 K κ k1 k2 k3 u1 u2 u3) (P2 K κ k1 k2 k3 u1 u2 u3) (P3 K κ k1 k2 k3 u1 u2 u3) = K.zero := by
  have e : d3 K k1 k2 k3 (P1 K κ k1 k2 k3 u1 u2 u3) (P2 K κ k1 k2 k3 u1 u2 u3) (P3 K κ k1 k2 k3 u1 u2 u3)
      = K.mul (d3 K k1 k2 k3 u1 u2 u3) (sub K K.one (K.mul κ (d3 K k1 k2 k3 k1 k2 k3))) := by
    unfold P1 P2 P3 d3; lib_ring
  rw [e, hκ]; lib_ring

theorem fixes (κ k1 k2 k3 u1 u2 u3 : R) (h : d3 K k1 k2 k3 u1 u2 u3 = K.zero) :
    P1 K κ k1 k2 k3 u1 u2 u3 = u1 ∧ P2 K κ k1 k2 k3 u1 u2 u3 = u2 ∧ P3 K κ k1 k2 k3 u1 u2 u3 = u3 := by
  unfold P1 P2 P3; rw [h]
  exact ⟨by lib_ring, by lib_ring, by lib_ring⟩

theorem idem (κ k1 k2 k3 u1 u2 u3 : R) (hκ : K.mul κ (d3 K k1 k2 k3 k1 k2 k3) = K.one) :
    P1 K κ k1 k2 k3 (P1 K κ k1 k2 k3 u1 u2 u3) (P2 K κ k1 k2 k3 u1 u2 u3) (P3 K κ k1 k2 k3 u1 u2 u3)
        = P1 K κ k1 k2 k3 u1 u2 u3 ∧
      P2 K κ k1 k2 k3 (P1 K κ k1 k2 k3 u1 u2 u3) (P2 K κ k1 k2 k3 u1 u2 u3) (P3 K κ k1 k2 k3 u1 u2 u3)
        = P2 K κ k1 k2 k3 u1 u2 u3 ∧
      P3 K κ k1 k2 k3 (P1 K κ k1 k2 k3 u1 u2 u3) (P2 K κ k1 k2 k3 u1 u2 u3) (P3 K κ k1 k2 k3 u1 u2 u3)
        = P3 K κ k1 k2 k3 u1 u2 u3 :=
  fixes K κ k1 k2 k3 _ _ _ (div_free K κ k1 k2 k3 u1 u2 u3 hκ)

end Ring

end Leray

#print axioms Leray.div_free
#print axioms Leray.fixes
#print axioms Leray.idem
