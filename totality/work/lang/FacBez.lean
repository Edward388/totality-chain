/-
  lang/FacBez — a Bézout identity for an approximate factorization, from the Bézout identity of a polynomial and
  its derivative (LGL P2d-0, T4, Tr23f-3d: an ℓ-adic factorization is lifted from precision ℓ^(2δ+1), δ = v_ℓ(D)).
  In polRing over a ring with a zero test, if
      h = a b + M e     and     A h + B h′ = D,
  then, with U = A b + B b′ and V = B a′,
      a U + b V = D − M (A e + B e′)                                                              (fac_bez)
  (a constant D and modulus M, as one-element lists). The same identity gives a Bézout identity for (a, a′) with
  the same constant (fac_bez_der): a (A b + B b′) + a′ (B b) = D − M (A e + B e′). Separability of the factors is
  thus controlled by the discriminant of h, whatever the precision M.
    der_lin, fac_bez, fac_bez_der
  Lean 4 core plus lang/DerProd; proofs by hand (lib_ring), no axioms.
-/
import lang.DerProd

namespace FacBez

open DetChain
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselDeg (mk_add mk_mul mk_scal ext_of_mk)
open HenselPoly (derivP)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- the derivative of a b + M e. -/
theorem der_lin (h a b e : List R) (M : R)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z b)) ((polRing K Z).mul (mk K Z [M]) (mk K Z e))) :
    mk K Z (derivP K h) = (polRing K Z).add ((polRing K Z).add ((polRing K Z).mul (mk K Z (derivP K a)) (mk K Z b))
        ((polRing K Z).mul (mk K Z a) (mk K Z (derivP K b))))
      ((polRing K Z).mul (mk K Z [M]) (mk K Z (derivP K e))) := by
  have e1 : mk K Z h = mk K Z (addR K (mulR K a b) (scal K M e)) := by
    rw [mk_add, mk_mul, mk_scal]; exact hh
  rw [mk_eq K Z _ _ (DerivCoef.deriv_ext K _ _ (ext_of_mk K Z _ _ e1)), mk_eq K Z _ _ (DerProd.der_add K _ _), mk_add,
    mk_eq K Z _ _ (DerProd.der_scal K M e), mk_scal, DerProd.der_mul K Z b a]

/-- **the Bézout identity of the factors.** -/
theorem fac_bez (h a b e A B : List R) (M D : R)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z b)) ((polRing K Z).mul (mk K Z [M]) (mk K Z e)))
    (hB : (polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h)))
      = mk K Z [D]) :
    (polRing K Z).add
        ((polRing K Z).mul (mk K Z a) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
          ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))))
        ((polRing K Z).mul (mk K Z b) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K a))))
      = (polRing K Z).add (mk K Z [D]) ((polRing K Z).mul (mk K Z [M])
          ((polRing K Z).neg ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e))
            ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e)))))) := by
  rw [← hB, der_lin K Z h a b e M hh, hh]
  lib_ring

/-- **the Bézout identity of a factor and its derivative.** -/
theorem fac_bez_der (h a b e A B : List R) (M D : R)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z b)) ((polRing K Z).mul (mk K Z [M]) (mk K Z e)))
    (hB : (polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h)))
      = mk K Z [D]) :
    (polRing K Z).add
        ((polRing K Z).mul (mk K Z a) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
          ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))))
        ((polRing K Z).mul (mk K Z (derivP K a)) ((polRing K Z).mul (mk K Z B) (mk K Z b)))
      = (polRing K Z).add (mk K Z [D]) ((polRing K Z).mul (mk K Z [M])
          ((polRing K Z).neg ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e))
            ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e)))))) := by
  rw [← hB, der_lin K Z h a b e M hh, hh]
  lib_ring

end

end FacBez

#print axioms FacBez.der_lin
#print axioms FacBez.fac_bez
#print axioms FacBez.fac_bez_der
