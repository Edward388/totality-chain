/-
  ym/VZAtom — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, atoms): the Z-powers of the head in the atoms
  w = Z^{2a}, y = Z^{2xo+1} (M = a + xo):
      e_head   Z^{2a·r + r²} = w^r · Z^{r²}
      e_U      Z^{2M+1} = w · y
      e_V      Z^{4M+4} = w² · y² · Z²
      e_W      Z^{2a+1} = w · Z
  Lean 4 core only, no axioms.
-/
import ym.VPairG

namespace VZAtom

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem e_head (Z : R) (a r : Nat) :
    pwR K Z (2 * a * r + r * r) = K.mul (pwR K (pwR K Z (2 * a)) r) (pwR K Z (r * r)) := by
  rw [GKS.pwR_add K Z (2 * a * r) (r * r), VPairG.pwR_mulN K Z (2 * a) r]

theorem e_U (Z : R) (a xo : Nat) :
    pwR K Z (2 * (a + xo) + 1) = K.mul (pwR K Z (2 * a)) (pwR K Z (2 * xo + 1)) := by
  rw [show 2 * (a + xo) + 1 = 2 * a + (2 * xo + 1) by lib_nat, GKS.pwR_add K Z (2 * a) (2 * xo + 1)]

theorem e_V (Z : R) (a xo : Nat) :
    pwR K Z (4 * (a + xo) + 4)
      = K.mul (K.mul (K.mul (pwR K Z (2 * a)) (pwR K Z (2 * a)))
          (K.mul (pwR K Z (2 * xo + 1)) (pwR K Z (2 * xo + 1)))) (pwR K Z 2) := by
  rw [show 4 * (a + xo) + 4 = (2 * a + 2 * a) + ((2 * xo + 1) + (2 * xo + 1)) + 2 by lib_nat,
    GKS.pwR_add K Z (2 * a + 2 * a + (2 * xo + 1 + (2 * xo + 1))) 2,
    GKS.pwR_add K Z (2 * a + 2 * a) (2 * xo + 1 + (2 * xo + 1)),
    GKS.pwR_add K Z (2 * a) (2 * a), GKS.pwR_add K Z (2 * xo + 1) (2 * xo + 1)]

theorem e_W (Z : R) (a : Nat) : pwR K Z (2 * a + 1) = K.mul (pwR K Z (2 * a)) Z := by
  rw [GKS.pwR_add K Z (2 * a) 1]
  show K.mul (pwR K Z (2 * a)) (K.mul K.one Z) = K.mul (pwR K Z (2 * a)) Z
  rw [K.one_mul]

end VZAtom

#print axioms VZAtom.e_head
#print axioms VZAtom.e_U
#print axioms VZAtom.e_V
#print axioms VZAtom.e_W
