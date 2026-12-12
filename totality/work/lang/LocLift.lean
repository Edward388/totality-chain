/-
  lang/LocLift — the ℓ-adic lifting of an approximate factorization controlled by a Bézout constant (LGL P2d-0, T4,
  Tr23f-3g, K6b: lang/FacBez, lang/FacInit and lang/HenselIter put together). In polRing over a ring with a zero
  test, let
      h = G1 b + M e     (G1 = g1 ++ [1], g1.length = r),        A h + B h′ = D,
      D = c w,     M = c (Q (c l)),     w′ w + k l = 1.
  With U = A b + B b′, V = B G1′ and W = −(A e + B e′) (lang/FacBez), the explicit Hensel sequence seqH started at
  (g1, b, e, 0, −k + (c Q) w′ W) satisfies HenselIter.Inv at scale Q l^n for every n (loc_lift): for each n,
      h = G1_n G2_n + c (Q l^n) (c l) e_n,     G1_n = g1_n ++ [1] monic of the same degree,
  with the same Bézout pair (w′ U, w′ V) and constant c. For c = ℓ^δ, l = ℓ, Q = 1: a factorization modulo
  ℓ^(2δ+1) lifts to every precision ℓ^(2δ+1+n).
    loc_lift
  Lean 4 core plus lang/FacBez and lang/FacInit; proofs by hand, no axioms.
-/
import lang.FacBez
import lang.FacInit
import lib.RingTac

namespace LocLift

open DetChain LibRing
open Found.Mot60 (ZTest PolT mk polRing)
open HenselPoly (derivP)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- **the lifting sequence of a Bézout-controlled factorization.** -/
theorem loc_lift (h g1 b e A B : List R) (r : Nat) (c w w' k l Q M D : R) (hr : g1.length = r)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) (mk K Z b))
      ((polRing K Z).mul (mk K Z [M]) (mk K Z e)))
    (hB : (polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h)))
      = mk K Z [D])
    (hD : D = K.mul c w) (hM : M = K.mul c (K.mul Q (K.mul c l)))
    (hw : K.add (K.mul w' w) (K.mul k l) = K.one) :
    ∀ n, HenselIter.Inv K Z h r
      ((polRing K Z).mul (mk K Z [w']) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
        ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))))
      ((polRing K Z).mul (mk K Z [w']) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K (g1 ++ [K.one])))))
      (polRing K Z).zero c l K.zero (K.mul Q (pw K l n))
      (HenselIter.seqH K Z
        ((polRing K Z).mul (mk K Z [w']) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
          ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))))
        ((polRing K Z).mul (mk K Z [w']) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K (g1 ++ [K.one])))))
        (polRing K Z).zero c l Q
        (g1, mk K Z b, mk K Z e, (polRing K Z).zero,
          (polRing K Z).add ((polRing K Z).neg (mk K Z [k])) ((polRing K Z).mul (mk K Z [K.mul c Q])
            ((polRing K Z).mul (mk K Z [w'])
              ((polRing K Z).neg ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e))
                ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e)))))))) n) := by
  subst hD hM
  have hb := FacBez.fac_bez K Z h (g1 ++ [K.one]) b e A B _ _ hh hB
  have hb' : (polRing K Z).add
      ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
        ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))))
      ((polRing K Z).mul (mk K Z b) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K (g1 ++ [K.one])))))
      = (polRing K Z).add (mk K Z [K.mul c w]) ((polRing K Z).mul (mk K Z [K.mul c (K.mul Q (K.mul c l))])
          ((polRing K Z).neg ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e))
            ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e)))))) := hb
  have h0 := FacInit.fac_init K Z h g1 r (mk K Z b) (mk K Z e) _ _ _ c w w' k l Q hr hh hw hb'
  have hQ : Q = K.mul Q (pw K l 0) := by
    show Q = K.mul Q K.one
    lib_ring
  exact HenselIter.hensel_iter K Z h r _ _ _ c l K.zero Q _ (HenselIter.inv_congr K Z h r _ _ _ c l K.zero Q _ _ hQ h0)

end

end LocLift

#print axioms LocLift.loc_lift
