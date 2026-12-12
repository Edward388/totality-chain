/-
  ym/VPairBoole — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e8-assembly): Boole-8 applied to the pair tail.
  With a = L+1, w = Z^{2a}, G = g[P3(p₀, p₁, p₂)](w, Z)  (p₀ = A − B·a², p₁ = −2a·B, p₂ = −B):
      tail_gq     Alt_m(k ↦ h_{A,B}(a+k)) = Z^{a²}·Alt_m(G)
      tail_boole  2⁸·Alt_m(k ↦ h_{A,B}(a+k)) = Z^{a²}·(head₈(G; m) + (−1)⁸·Alt_m(Δ⁸G))
  (head₈ = BooleAlt.head; the remainder Alt_m(Δ⁸G) is bounded by VPairRem.rem_P.)
  Lean 4 core only, no axioms.
-/
import ym.VPairRem
import ym.BooleAlt

namespace VPairBoole

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- G = g[P3(p₀, p₁, p₂)](Z^{2a}, Z) -/
def Gq (Z A B : R) (a : Nat) : Nat → R :=
  R2aDiff.gq K (VPairRem.P3 K (K.add A (K.neg (K.mul B (K.mul (cN K a) (cN K a)))))
    (K.neg (K.mul (K.mul (cN K 2) (cN K a)) B)) (K.neg B)) (pwR K Z (2 * a)) Z

theorem tail_gq (Z A B : R) (a m : Nat) :
    BooleAlt.alt K (fun k => VThetaAB.hAB K Z A B (a + k)) m = K.mul (pwR K Z (a * a)) (BooleAlt.alt K (Gq K Z A B a) m) := by
  have pt : ∀ k, VThetaAB.hAB K Z A B (a + k)
      = K.add (K.mul (pwR K Z (a * a)) (Gq K Z A B a k)) (K.mul K.zero (Gq K Z A B a k)) := by
    intro k
    rw [VPairG.g_shift]
    unfold Gq R2aDiff.gq
    rw [VPairRem.P_eq]
    generalize VPairRem.P3 K (K.add A (K.neg (K.mul B (K.mul (cN K a) (cN K a)))))
      (K.neg (K.mul (K.mul (cN K 2) (cN K a)) B)) (K.neg B) k = r
    generalize pwR K Z (a * a) = p
    generalize pwR K (pwR K Z (2 * a)) k = s
    generalize pwR K Z (k * k) = t
    lib_ring
  rw [R2aLin.alt_congr K _ _ pt m, R2aLin.alt_lin K _ K.zero _ _ m]
  generalize BooleAlt.alt K (Gq K Z A B a) m = x
  generalize pwR K Z (a * a) = p
  lib_ring

/-- **Boole-8 on the pair tail** -/
theorem tail_boole (Z A B : R) (a m : Nat) :
    K.mul (BooleAlt.two K 8) (BooleAlt.alt K (fun k => VThetaAB.hAB K Z A B (a + k)) m)
      = K.mul (pwR K Z (a * a)) (K.add (BooleAlt.head K (Gq K Z A B a) m 8)
          (K.mul (AltSplit.sgn K 8) (BooleAlt.alt K (BooleAlt.dltK K (Gq K Z A B a) 8) m))) := by
  rw [tail_gq, ← BooleAlt.boole]
  generalize BooleAlt.alt K (Gq K Z A B a) m = x
  generalize pwR K Z (a * a) = p
  generalize BooleAlt.two K 8 = t
  lib_ring

end VPairBoole

#print axioms VPairBoole.tail_gq
#print axioms VPairBoole.tail_boole
