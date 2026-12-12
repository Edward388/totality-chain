/-
  ym/PolyAbs — T45C-CL1-G-b: a polynomial factor in the level is absorbed by enlarging the cone parameter by a
  fixed constant:
      (k + 1)³ y^k ≤ (8 y)^k      (0 ≤ y)
  from k + 1 ≤ 2^k (ym/ConeBound.cN_le_pow2).  So the factor (k + 1)³ of the SU(2) bound
  Σ_j d_j² h_{jk} ≤ (k + 1)³ S(y) is paid for by y ↦ 8y, harmless at strong coupling where one block step
  sends y^l to about y^{4l}.
    cube        the cube of an element
    cube_le     0 ≤ a ≤ b ⇒ a³ ≤ b³
    poly_abs    the statement above
  Lean 4 core only, no axioms.
-/
import ym.ConeBound
import ym.GaussMom
import ym.GKS2
import ym.B2Box
import ym.AreaLower

namespace PolyAbs

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def cube (a : R) : R := K.mul (K.mul a a) a

theorem cube_le (a b : R) (ha : O.le K.zero a) (hab : O.le a b) : O.le (cube K a) (cube K b) := by
  have h2 := GaussMom.mul_le2 K O a b a b ha ha hab hab
  exact GaussMom.mul_le2 K O _ _ a b (O.mul_nonneg _ _ ha ha) ha h2 hab

/-- **polynomial absorption** -/
theorem poly_abs (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (k : Nat) :
    O.le (K.mul (cube K (cN K (k + 1))) (pwR K y k))
      (pwR K (K.mul (cube K (SU2Strong4D.two K)) y) k) := by
  have c := cube_le K O _ _ (B2Box.cN_nn K O h1 (k + 1)) (ConeBound.cN_le_pow2 K O h1 k)
  have s := O.mul_le_mul_right _ _ _ c (AreaLower.pw_nn K O y hy0 h1 k)
  have e : pwR K (K.mul (cube K (SU2Strong4D.two K)) y) k =
      K.mul (cube K (pwR K (SU2Strong4D.two K) k)) (pwR K y k) := by
    unfold cube
    rw [GKS2.pwR_mul K, GKS2.pwR_mul K, GKS2.pwR_mul K]
  rw [e]; exact s

end PolyAbs

#print axioms PolyAbs.cube_le
#print axioms PolyAbs.poly_abs
