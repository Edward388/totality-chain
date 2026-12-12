/-
  lang/FacDerBez — a factor inherits the Bézout identity with its derivative, with the same constant (LGL P2d-0,
  T4, Tr23f-3g, K6d-2: the recursion of the ℓ-adic factorization keeps δ = v_ℓ(D)). In polRing over a ring with a
  zero test, if
      h = a b + (M s) e     and     A h + B h′ = D + M E,
  then there are lists A1, B1, E1 with
      A1 a + B1 a′ = D + M E1                                                                      (fac_der_bez)
  namely A1 = A b + B b′, B1 = B b, E1 = E − s (A e + B e′) — the hypothesis form of lang/LocLiftE for the factor a.
    fac_der_bez
  Lean 4 core plus lang/FacBez; proofs by hand (lib_ring), no axioms.
-/
import lang.FacBez
import lib.RingTac

namespace FacDerBez

open DetChain LibRing
open Found.Mot60 (ZTest PolT mk polRing mk_val)
open HenselDeg (mk_cmul)
open HenselPoly (derivP)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- **the Bézout identity of a factor and its derivative, modulo M.** -/
theorem fac_der_bez (h a b e A B E : List R) (M s D : R)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z b))
      ((polRing K Z).mul (mk K Z [K.mul M s]) (mk K Z e)))
    (hB : (polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h)))
      = (polRing K Z).add (mk K Z [D]) ((polRing K Z).mul (mk K Z [M]) (mk K Z E))) :
    Exists fun A1 : List R => Exists fun B1 : List R => Exists fun E1 : List R =>
      (polRing K Z).add ((polRing K Z).mul (mk K Z A1) (mk K Z a)) ((polRing K Z).mul (mk K Z B1) (mk K Z (derivP K a)))
        = (polRing K Z).add (mk K Z [D]) ((polRing K Z).mul (mk K Z [M]) (mk K Z E1)) := by
  refine ⟨((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))).1,
    ((polRing K Z).mul (mk K Z B) (mk K Z b)).1,
    ((polRing K Z).add (mk K Z E) ((polRing K Z).neg ((polRing K Z).mul (mk K Z [s])
      ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e))))))).1, ?_⟩
  rw [mk_val, mk_val, mk_val]
  have hd := FacBez.der_lin K Z h a b e (K.mul M s) hh
  have key : (polRing K Z).add ((polRing K Z).mul ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
        ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))) (mk K Z a))
        ((polRing K Z).mul ((polRing K Z).mul (mk K Z B) (mk K Z b)) (mk K Z (derivP K a)))
      = (polRing K Z).add ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h))
          ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h))))
          ((polRing K Z).neg ((polRing K Z).mul (mk K Z [K.mul M s]) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e))
            ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e)))))) := by
    rw [hd, hh]
    lib_ring
  rw [key, hB, mk_cmul K Z M s]
  lib_ring

end

end FacDerBez

#print axioms FacDerBez.fac_der_bez
