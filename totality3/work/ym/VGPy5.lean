/-
  ym/VGPy5 — T45, G56e-4b5f (a), pair route (step e8b-L2, y-bracket of degree 5/6): VGPy.gP_y with
  ylo = Tr(2xo+1, 5), yhi = Tr(2xo+1, 6) (BonfK.lo_odd / up_even).  The bracket of degree 3/4 is too weak at
  xo·x = 1/4 (the z⁰ part cancels to 10⁻⁶ of its size); degree 5/6 keeps ≥ 0.67 of gP on spot checks.
  lowB names the lower bound (a polynomial in Z, a, xo, ylo, yhi).  Lean 4 core only, no axioms.
-/
import ym.VGPy

namespace VGPy5

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the lower bound of VGPy.gP_y -/
def lowB (Z ylo yhi : R) (a xo : Nat) : R :=
  K.add (RingD.evP K (fun c => c) (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 4))) [VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP0, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP1, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP2, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP3, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP4, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP5, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP6, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP7, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP8, VGPlo.sT K (cN K a) (cN K xo) ylo Z VGPlo.PP9])
    (K.neg (RingD.evP K (fun c => c) (K.add K.one (K.neg (BonfK.Tr K Z (2 * a) 3))) [VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM0, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM1, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM2, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM3, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM4, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM5, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM6, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM7, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM8, VGPlo.sT K (cN K a) (cN K xo) yhi Z VGPlo.PM9]))

theorem lowB_le (h1 : O.le K.zero K.one) (Z ylo yhi : R) (a xo : Nat)
    (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (h4 : O.le (BonfK.Tr K Z (2 * a) 4) K.one)
    (hy0 : O.le K.zero ylo) (hyl : O.le ylo (pwR K Z (2 * xo + 1))) (hyu : O.le (pwR K Z (2 * xo + 1)) yhi) :
    O.le (lowB K Z ylo yhi a xo) (VH8Poly.gP K Z a xo) :=
  VGPy.gP_y K O h1 Z ylo yhi a xo hZ0 hZ1 h4 hy0 hyl hyu

/-- **gP ≥ lowB with the degree-5/6 brackets of y = Z^(2xo+1)** -/
theorem gP_y5 (h1 : O.le K.zero K.one) (Z : R) (a xo : Nat)
    (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (h4 : O.le (BonfK.Tr K Z (2 * a) 4) K.one)
    (hy0 : O.le K.zero (BonfK.Tr K Z (2 * xo + 1) 5)) :
    O.le (lowB K Z (BonfK.Tr K Z (2 * xo + 1) 5) (BonfK.Tr K Z (2 * xo + 1) 6) a xo) (VH8Poly.gP K Z a xo) :=
  lowB_le K O h1 Z _ _ a xo hZ0 hZ1 h4 hy0 (BonfK.lo_odd K O h1 Z hZ0 hZ1 (2 * xo + 1) 2)
    (BonfK.up_even K O h1 Z hZ0 hZ1 (2 * xo + 1) 3)

end VGPy5

#print axioms VGPy5.lowB_le
#print axioms VGPy5.gP_y5
