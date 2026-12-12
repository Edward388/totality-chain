/-
  lang/DualL — T49 (primary elements, step 1): **dual numbers R[π]/(π²) over a commutative ring R**, and the
  ring maps ψ_c : (a, b) ↦ (a, c·b) (on R[ζ]/(1 − ζ)² this is σ_c, since (1 + π)^c = 1 + cπ).
    D, dext, dring       the ring structure on R × R, (a, b)(a', b') = (aa', ab' + ba')
    pi, pi_sq            π = (0, 1), π² = 0
    psi, psi_add, psi_mul, psi_one, psi_pi      ψ_c is a ring map with ψ_c(1 + π) = 1 + cπ
    snd_mul_zero         b = b' = 0 ⇒ the π-part of the product is 0
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace DualL

open DetChain

variable {R : Type} (K : CRing R)

theorem dext {a b c d : R} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by rw [h1, h2]

def dadd (x y : R × R) : R × R := (K.add x.1 y.1, K.add x.2 y.2)
def dmul (x y : R × R) : R × R := (K.mul x.1 y.1, K.add (K.mul x.1 y.2) (K.mul x.2 y.1))
def dneg (x : R × R) : R × R := (K.neg x.1, K.neg x.2)

/-- **R[π]/(π²)**. -/
def dring : CRing (R × R) where
  add := dadd K
  mul := dmul K
  neg := dneg K
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun a b c => by
    show (K.add (K.add a.1 b.1) c.1, K.add (K.add a.2 b.2) c.2) = (K.add a.1 (K.add b.1 c.1), K.add a.2 (K.add b.2 c.2))
    exact dext (by lib_ring) (by lib_ring)
  add_comm := fun a b => by
    show (K.add a.1 b.1, K.add a.2 b.2) = (K.add b.1 a.1, K.add b.2 a.2)
    exact dext (by lib_ring) (by lib_ring)
  zero_add := fun a => by
    show (K.add K.zero a.1, K.add K.zero a.2) = a
    exact dext (by lib_ring) (by lib_ring)
  add_neg := fun a => by
    show (K.add a.1 (K.neg a.1), K.add a.2 (K.neg a.2)) = (K.zero, K.zero)
    exact dext (by lib_ring) (by lib_ring)
  mul_assoc := fun a b c => by
    show (K.mul (K.mul a.1 b.1) c.1, K.add (K.mul (K.mul a.1 b.1) c.2) (K.mul (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) c.1))
      = (K.mul a.1 (K.mul b.1 c.1), K.add (K.mul a.1 (K.add (K.mul b.1 c.2) (K.mul b.2 c.1))) (K.mul a.2 (K.mul b.1 c.1)))
    exact dext (by lib_ring) (by lib_ring)
  mul_comm := fun a b => by
    show (K.mul a.1 b.1, K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) = (K.mul b.1 a.1, K.add (K.mul b.1 a.2) (K.mul b.2 a.1))
    exact dext (by lib_ring) (by lib_ring)
  one_mul := fun a => by
    show (K.mul K.one a.1, K.add (K.mul K.one a.2) (K.mul K.zero a.1)) = a
    exact dext (by lib_ring) (by lib_ring)
  distrib := fun a b c => by
    show (K.mul a.1 (K.add b.1 c.1), K.add (K.mul a.1 (K.add b.2 c.2)) (K.mul a.2 (K.add b.1 c.1)))
      = (K.add (K.mul a.1 b.1) (K.mul a.1 c.1),
          K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.add (K.mul a.1 c.2) (K.mul a.2 c.1)))
    exact dext (by lib_ring) (by lib_ring)

def pi : R × R := (K.zero, K.one)

theorem pi_sq : (dring K).mul (pi K) (pi K) = (dring K).zero := by
  show (K.mul K.zero K.zero, K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = (K.zero, K.zero)
  exact dext (by lib_ring) (by lib_ring)

/-- ψ_c(a, b) = (a, c·b). -/
def psi (c : R) (x : R × R) : R × R := (x.1, K.mul c x.2)

theorem psi_add (c : R) (x y : R × R) : psi K c ((dring K).add x y) = (dring K).add (psi K c x) (psi K c y) := by
  show (K.add x.1 y.1, K.mul c (K.add x.2 y.2)) = (K.add x.1 y.1, K.add (K.mul c x.2) (K.mul c y.2))
  exact dext rfl (by lib_ring)

theorem psi_mul (c : R) (x y : R × R) : psi K c ((dring K).mul x y) = (dring K).mul (psi K c x) (psi K c y) := by
  show (K.mul x.1 y.1, K.mul c (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)))
    = (K.mul x.1 y.1, K.add (K.mul x.1 (K.mul c y.2)) (K.mul (K.mul c x.2) y.1))
  exact dext rfl (by lib_ring)

theorem psi_one (c : R) : psi K c (dring K).one = (dring K).one := by
  show (K.one, K.mul c K.zero) = (K.one, K.zero)
  exact dext rfl (by lib_ring)

theorem psi_pi (c : R) : psi K c ((dring K).add (dring K).one (pi K)) = (dring K).add (dring K).one ((dring K).mul (c, K.zero) (pi K)) := by
  show (K.add K.one K.zero, K.mul c (K.add K.zero K.one))
    = (K.add K.one (K.mul c K.zero), K.add K.zero (K.add (K.mul c K.one) (K.mul K.zero K.zero)))
  exact dext (by lib_ring) (by lib_ring)

theorem snd_mul_zero (x y : R × R) (hx : x.2 = K.zero) (hy : y.2 = K.zero) : ((dring K).mul x y).2 = K.zero := by
  show K.add (K.mul x.1 y.2) (K.mul x.2 y.1) = K.zero
  rw [hx, hy]
  lib_ring

end DualL

#print axioms DualL.dext
#print axioms DualL.dring
#print axioms DualL.pi_sq
#print axioms DualL.psi_add
#print axioms DualL.psi_mul
#print axioms DualL.psi_one
#print axioms DualL.psi_pi
#print axioms DualL.snd_mul_zero
