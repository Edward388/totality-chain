/-
  lib/EsymProdRS.lean — T46 shared library: in degree 2 the tensor-product root list of lib/EsymProdL is exactly the
  Rankin-Selberg list of lib/TlatRSRoots, so the coefficients proved there are the coefficients of the general
  construction.
    prod_rts1   prodList (rts al1 be1 1 0) (rts al2 be2 1 0) = rsl al1 be1 al2 be2
    prod_e1     e_1 = a1 a2
    prod_e2     e_2 = d1 a2^2 + d2 a1^2 - 2 d1 d2
    prod_e3     e_3 = a1 a2 d1 d2
    prod_e4     e_4 = d1^2 d2^2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymProdFE

namespace LibEsymProdRS
open DetChain LibRing LibNewton LibEsymProdL LibTlatSymEsym LibTlatRSRoots

section
variable {V : Type} (K : CRing V)
variable (al1 be1 al2 be2 a1 d1 a2 d2 : V)

/-- **The degree-2 tensor-product list is the Rankin-Selberg list.** -/
theorem prod_rts1 :
    prodList K (rts K al1 be1 1 0) (rts K al2 be2 1 0) = rsl K al1 be1 al2 be2 := by
  have h1 : LibTlatUpPow.pw K al1 1 = K.mul K.one al1 := rfl
  have h2 : LibTlatUpPow.pw K be1 1 = K.mul K.one be1 := rfl
  have h3 : LibTlatUpPow.pw K al2 1 = K.mul K.one al2 := rfl
  have h4 : LibTlatUpPow.pw K be2 1 = K.mul K.one be2 := rfl
  have h0 : LibTlatUpPow.pw K be1 0 = K.one := rfl
  have h0' : LibTlatUpPow.pw K be2 0 = K.one := rfl
  show [K.mul (K.mul (LibTlatUpPow.pw K al1 1) (LibTlatUpPow.pw K be1 0))
          (K.mul (LibTlatUpPow.pw K al2 1) (LibTlatUpPow.pw K be2 0)),
        K.mul (K.mul (LibTlatUpPow.pw K al1 1) (LibTlatUpPow.pw K be1 0)) (LibTlatUpPow.pw K be2 1),
        K.mul (LibTlatUpPow.pw K be1 1) (K.mul (LibTlatUpPow.pw K al2 1) (LibTlatUpPow.pw K be2 0)),
        K.mul (LibTlatUpPow.pw K be1 1) (LibTlatUpPow.pw K be2 1)]
      = [K.mul al1 al2, K.mul al1 be2, K.mul be1 al2, K.mul be1 be2]
  rw [h1, h2, h3, h4, h0, h0',
    show K.mul (K.mul (K.mul K.one al1) K.one) (K.mul (K.mul K.one al2) K.one)
      = K.mul al1 al2 from by lib_ring,
    show K.mul (K.mul (K.mul K.one al1) K.one) (K.mul K.one be2) = K.mul al1 be2 from by lib_ring,
    show K.mul (K.mul K.one be1) (K.mul (K.mul K.one al2) K.one) = K.mul be1 al2 from by lib_ring,
    show K.mul (K.mul K.one be1) (K.mul K.one be2) = K.mul be1 be2 from by lib_ring]

theorem prod_e1 (ha1 : a1 = K.add al1 be1) (ha2 : a2 = K.add al2 be2) :
    esym K (prodList K (rts K al1 be1 1 0) (rts K al2 be2 1 0)) 1 = K.mul a1 a2 := by
  rw [prod_rts1 K al1 be1 al2 be2]
  exact rs_e1 K al1 be1 al2 be2 a1 a2 ha1 ha2

theorem prod_e2 (ha1 : a1 = K.add al1 be1) (ha2 : a2 = K.add al2 be2)
    (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    esym K (prodList K (rts K al1 be1 1 0) (rts K al2 be2 1 0)) 2
      = K.add (K.add (K.mul d1 (K.mul a2 a2)) (K.mul d2 (K.mul a1 a1)))
        (K.neg (K.mul (K.add K.one K.one) (K.mul d1 d2))) := by
  rw [prod_rts1 K al1 be1 al2 be2]
  exact rs_e2 K al1 be1 al2 be2 a1 d1 a2 d2 ha1 ha2 hd1 hd2

theorem prod_e3 (ha1 : a1 = K.add al1 be1) (ha2 : a2 = K.add al2 be2)
    (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    esym K (prodList K (rts K al1 be1 1 0) (rts K al2 be2 1 0)) 3
      = K.mul (K.mul a1 a2) (K.mul d1 d2) := by
  rw [prod_rts1 K al1 be1 al2 be2]
  exact rs_e3 K al1 be1 al2 be2 a1 d1 a2 d2 ha1 ha2 hd1 hd2

theorem prod_e4 (hd1 : d1 = K.mul al1 be1) (hd2 : d2 = K.mul al2 be2) :
    esym K (prodList K (rts K al1 be1 1 0) (rts K al2 be2 1 0)) 4
      = K.mul (K.mul d1 d1) (K.mul d2 d2) := by
  rw [prod_rts1 K al1 be1 al2 be2]
  exact rs_e4 K al1 be1 al2 be2 d1 d2 hd1 hd2
end

end LibEsymProdRS

#print axioms LibEsymProdRS.prod_rts1
#print axioms LibEsymProdRS.prod_e1
#print axioms LibEsymProdRS.prod_e2
#print axioms LibEsymProdRS.prod_e3
#print axioms LibEsymProdRS.prod_e4
