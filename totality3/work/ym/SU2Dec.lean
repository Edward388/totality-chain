/-
  ym/SU2Dec — T45C-CL1-G-b step 4d: decimation closes the SU(2) block step on the same cone.  If
  0 ≤ c_k ≤ B w^k with w = 8 y² (ym/SU2Cone.cone_back), then the decimated coefficient c_k⁴ satisfies
      c_k⁴ ≤ B⁴ (w²)^{k + k},
  i.e. the cone 0 ≤ b_k ≤ A y'^{2k} again, with A = B⁴ and y' = w² = 64 y⁴ (ym/FusionDec.pw4_le): one full step maps
  the cone parameter y ↦ 64 y⁴, a contraction once 64 y³ < 1.
    pw_four     w^{4k} = (w²)^{k + k}
    dec_cone    the statement above
  Lean 4 core only, no axioms.
-/
import ym.SU2Cone
import ym.FusionDec

namespace SU2Dec

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_four (w : R) (k : Nat) : pwR K w (k + k + (k + k)) = pwR K (K.mul w w) (k + k) := by
  rw [GKS2.pwR_mul K, ← GKS.pwR_add]

/-- **decimation returns to the cone** -/
theorem dec_cone (B w c : R) (k : Nat) (hc0 : O.le K.zero c) (hc : O.le c (K.mul B (pwR K w k))) :
    O.le (K.mul (K.mul c c) (K.mul c c))
      (K.mul (K.mul (K.mul B B) (K.mul B B)) (pwR K (K.mul w w) (k + k))) := by
  have s := FusionDec.pw4_le K O c B w k hc0 hc
  rw [pw_four K w k] at s
  exact s

end SU2Dec

#print axioms SU2Dec.pw_four
#print axioms SU2Dec.dec_cone
