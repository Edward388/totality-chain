/-
  lang/EtaleComp — LGL Shimura step, piece E1 (composition of standard étale maps). For a tower
  R → R[x]/(f) → R[x, y]/(f, g(x, y)) the Jacobian matrix of (f, g) in (x, y) is lower triangular,
      ( f'   0  )
      ( g_x  g_y ),   det = f' g_y  whatever g_x is                       (jac_tri)
  so if a f + b f' = 1 (the first step is standard étale) and c g + d g_y = 1 (the second step is standard étale over
  R[x]/(f)), the composite certificate is
      (a − a c g) f + c g + (b d) det = 1                                  (comp_unit)
  and the composite R → R[x, y]/(f, g) is étale: étale maps are closed under composition (E1 row of LANGLANDS_MAP,
  after the product case lang/EtaleProd, which is the special case g_x = 0).
    jac_tri, comp_unit
  Lean 4 core plus lang/FrobTrace2 (2 × 2 matrices) and lang/EtaleProd; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2
import lang.EtaleProd
import lib.RingTac

namespace EtaleComp

open DetChain LibRing FrobTrace2

section
variable {P : Type} (K : CRing P)

/-- **the Jacobian of a tower is lower triangular with determinant f' g_y.** -/
theorem jac_tri (f' gx gy : P) : det K ⟨f', K.zero, gx, gy⟩ = K.mul f' gy := by
  show K.add (K.mul f' gy) (K.neg (K.mul K.zero gx)) = K.mul f' gy
  lib_ring

/-- **the composite of two standard étale steps has an invertible Jacobian modulo (f, g).** -/
theorem comp_unit (f f' g gx gy a b c d : P) (h1 : K.add (K.mul a f) (K.mul b f') = K.one)
    (h2 : K.add (K.mul c g) (K.mul d gy) = K.one) :
    K.add (K.add (K.mul (K.add a (K.neg (K.mul (K.mul a c) g))) f) (K.mul c g))
      (K.mul (K.mul b d) (det K ⟨f', K.zero, gx, gy⟩)) = K.one := by
  rw [jac_tri K f' gx gy]
  exact EtaleProd.jac_unit K f f' g gy a b c d h1 h2

end

end EtaleComp

#print axioms EtaleComp.jac_tri
#print axioms EtaleComp.comp_unit
