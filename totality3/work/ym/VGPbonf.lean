/-
  ym/VGPbonf — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L2): the lower bracket of gP (VGPlo.gP_lo) with the
  closed-form bounds of z = 1 − Z^{2a} from the alternating binomial truncations (BonfK, x = 1 − Z):
      Tr(2a, 3) ≤ Z^{2a} ≤ Tr(2a, 4)   ⇒   z ∈ [1 − Tr(2a, 4), 1 − Tr(2a, 3)],
      gP_bonf   0 ≤ Z ≤ 1, Tr(2a, 4) ≤ 1  ⇒  evP (1 − Tr₄) [P_j] − evP (1 − Tr₃) [M_j] ≤ gP(a, xo, Z^{2a}, Z^{2xo+1}, Z).
  Lean 4 core only, no axioms.
-/
import ym.VGPlo
import ym.BonfK
import ym.N0BandM

namespace VGPbonf

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- a ≤ b  ⇒  1 − b ≤ 1 − a -/
theorem one_sub_le (O : ORing K) (a b : R) (h : O.le a b) :
    O.le (K.add K.one (K.neg b)) (K.add K.one (K.neg a)) :=
  O.add_le_add _ _ _ _ (O.le_refl K.one) (RingDMono.neg_le_neg K O a b h)

/-- 0 ≤ a  ⇒  0 ≤ 1 − (1 − a)… stated as: b ≤ 1 ⇒ 0 ≤ 1 − b -/
theorem zero_le_one_sub (O : ORing K) (b : R) (h : O.le b K.one) : O.le K.zero (K.add K.one (K.neg b)) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg b))
  rw [K.add_neg] at s
  exact s

theorem pwR_nn (O : ORing K) (h1 : O.le K.zero K.one) (Z : R) (hZ : O.le K.zero Z) (n : Nat) :
    O.le K.zero (pwR K Z n) := by
  rw [N0BandM.pwR_pw K Z n]
  exact PolyBox.pw_nn K O h1 Z hZ n

/-- **gP bounded below through the Bonferroni brackets of Z^{2a}** -/
theorem gP_bonf (O : ORing K) (h1 : O.le K.zero K.one) (Z : R) (a xo : Nat)
    (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (h4 : O.le (BonfK.Tr K Z (2 * a) 4) K.one) :
    O.le (K.add (RingD.evP K (fun c => c) (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 4))) [VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP0, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP1, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP2, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP3, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP4, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP5, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP6, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP7, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP8, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PP9])
        (K.neg (RingD.evP K (fun c => c) (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 3))) [VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM0, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM1, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM2, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM3, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM4, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM5, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM6, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM7, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM8, VGPlo.sT K (cN K a) (cN K xo) (pwR K Z (2 * xo + 1)) Z VGPlo.PM9])))
      (VH8Poly.gP K Z a xo) := by
  have hup : O.le (pwR K Z (2 * a)) (BonfK.Tr K Z (2 * a) 4) := BonfK.up_even K O h1 Z hZ0 hZ1 (2 * a) 2
  have hlo : O.le (BonfK.Tr K Z (2 * a) 3) (pwR K Z (2 * a)) := BonfK.lo_odd K O h1 Z hZ0 hZ1 (2 * a) 1
  have hz : pwR K Z (2 * a) = K.add K.one (K.neg (K.add K.one (K.neg (pwR K Z (2 * a))))) := by
    generalize pwR K Z (2 * a) = w
    lib_ring
  exact VGPlo.gP_lo K O h1 Z (K.add K.one (K.neg (pwR K Z (2 * a)))) _ _ a xo hZ0
    (pwR_nn K O h1 Z hZ0 (2 * xo + 1)) hz (zero_le_one_sub K O _ h4)
    (one_sub_le K O _ _ hup) (one_sub_le K O _ _ hlo)

end VGPbonf

#print axioms VGPbonf.one_sub_le
#print axioms VGPbonf.zero_le_one_sub
#print axioms VGPbonf.pwR_nn
#print axioms VGPbonf.gP_bonf
