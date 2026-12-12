/-
  ym/FusionDec — T45C-CL1-G-b step 3: the decimation half of a Migdal step on normalised character coefficients
  (b ↦ b⁴, Schur ratios multiply under gluing, ym/Block2D, for every compact group) on the cone bound:
      0 ≤ b ≤ C y^l  ⇒  0 ≤ b⁴ ≤ C⁴ y^{4l}.
  Together with ym/FusionNorm (bond moving halves the cone exponent and brings in the constant C(y)) this is the
  decimation half of one Migdal step; the bookkeeping of the full step is CL1-G-b step 4.
    pw4_le      the statement above
  Lean 4 core only, no axioms.
-/
import ym.FusionNorm
import ym.CSGap

namespace FusionDec

open YMChain LinkIntegral CSGap

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw4_le (b C y : R) (l : Nat) (hb0 : O.le K.zero b) (hb : O.le b (K.mul C (pwR K y l))) :
    O.le (K.mul (K.mul b b) (K.mul b b))
      (K.mul (K.mul (K.mul C C) (K.mul C C)) (pwR K y (l + l + (l + l)))) := by
  have s1 := sq_mono K O _ _ hb0 hb
  have hbb : O.le K.zero (K.mul b b) := O.mul_nonneg _ _ hb0 hb0
  have s2 := sq_mono K O _ _ hbb s1
  have e : K.mul (K.mul (K.mul C (pwR K y l)) (K.mul C (pwR K y l))) (K.mul (K.mul C (pwR K y l)) (K.mul C (pwR K y l))) =
      K.mul (K.mul (K.mul C C) (K.mul C C)) (pwR K y (l + l + (l + l))) := by
    rw [GKS.pwR_add K y (l + l) (l + l), GKS.pwR_add K y l l]
    generalize pwR K y l = p
    lib_ring
  rw [e] at s2
  exact s2

end FusionDec

#print axioms FusionDec.pw4_le
