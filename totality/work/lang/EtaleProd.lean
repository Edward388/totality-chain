/-
  lang/EtaleProd — LGL Shimura step, piece E1 (products of standard étale algebras). If R[x]/(f) and R[y]/(g) are
  standard étale (a f + b f' = 1, c g + d g' = 1), then R[x, y]/(f, g) is étale over R: its Jacobian determinant
  det (∂(f, g)/∂(x, y)) = f'(x) g'(y) is a unit modulo (f, g), with explicit certificate
      (a − a c g) f + c g + (b d)(f' g') = 1                        (jac_unit)
  so étale algebras are closed under tensor products (the fibre product of étale maps is étale), the second
  composition rule of E1 after lang/EtaleAlg (factors and coprime products). The Jacobian of the diagonal system is
  the product of the derivatives (jac_diag).
    jac_diag, jac_unit
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace EtaleProd

open DetChain LibRing

section
variable {P : Type} (K : CRing P)

/-- **the Jacobian of (f(x), g(y)) is f'(x) g'(y): ∂f/∂y = ∂g/∂x = 0.** -/
theorem jac_diag (fx gy : P) : K.add (K.mul fx gy) (K.neg (K.mul K.zero K.zero)) = K.mul fx gy := by
  lib_ring

/-- **(a − a c g) f + c g + (b d)(f' g') = 1.** -/
theorem jac_unit (f f' g g' a b c d : P) (h1 : K.add (K.mul a f) (K.mul b f') = K.one)
    (h2 : K.add (K.mul c g) (K.mul d g') = K.one) :
    K.add (K.add (K.mul (K.add a (K.neg (K.mul (K.mul a c) g))) f) (K.mul c g)) (K.mul (K.mul b d) (K.mul f' g')) = K.one := by
  have e : K.add (K.add (K.mul (K.add a (K.neg (K.mul (K.mul a c) g))) f) (K.mul c g)) (K.mul (K.mul b d) (K.mul f' g'))
      = K.add (K.add (K.add (K.mul a f) (K.mul c g)) (K.neg (K.mul (K.mul a f) (K.mul c g))))
          (K.mul (K.mul b f') (K.mul d g')) := by lib_ring
  have hb : K.mul b f' = K.add K.one (K.neg (K.mul a f)) := by rw [← h1]; lib_ring
  have hd : K.mul d g' = K.add K.one (K.neg (K.mul c g)) := by rw [← h2]; lib_ring
  rw [e, hb, hd]
  lib_ring

end

end EtaleProd

#print axioms EtaleProd.jac_diag
#print axioms EtaleProd.jac_unit
