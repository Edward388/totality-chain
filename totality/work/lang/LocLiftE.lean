/-
  lang/LocLiftE — lang/LocLift with a Bézout identity of h and h′ that holds only modulo M (LGL P2d-0, T4,
  Tr23f-3g, K6d-1: the factors G1_n of a lifted factorization have such a Bézout identity, lang/FacBez.fac_bez_der,
  so the recursion on factors needs it). In polRing over a ring with a zero test, if
      h = a b + M e     and     A h + B h′ = D + M E,
  then with U = A b + B b′, V = B a′:
      a U + b V = D + M (E − (A e + B e′))                                                        (fac_bez_e)
  and, for a = g1 ++ [1], D = c w, M = c (Q (c l)), w′ w + k l = 1, the Hensel sequence lifts the factorization at
  every scale Q l^n with a fixed Bézout pair (loc_lift_e; E = [] gives lang/LocLift).
    fac_bez_e, loc_lift_e
  Lean 4 core plus lang/FacBez and lang/FacInit; proofs by hand (lib_ring), no axioms.
-/
import lang.FacBez
import lang.FacInit
import lib.RingTac

namespace LocLiftE

open DetChain LibRing
open Found.Mot60 (ZTest PolT mk polRing)
open HenselPoly (derivP)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- **the Bézout identity of the factors, with an error term.** -/
theorem fac_bez_e (h a b e A B E : List R) (M D : R)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z b)) ((polRing K Z).mul (mk K Z [M]) (mk K Z e)))
    (hB : (polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h)))
      = (polRing K Z).add (mk K Z [D]) ((polRing K Z).mul (mk K Z [M]) (mk K Z E))) :
    (polRing K Z).add
        ((polRing K Z).mul (mk K Z a) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
          ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))))
        ((polRing K Z).mul (mk K Z b) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K a))))
      = (polRing K Z).add (mk K Z [D]) ((polRing K Z).mul (mk K Z [M])
          ((polRing K Z).add (mk K Z E) ((polRing K Z).neg ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e))
            ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e))))))) := by
  have key : (polRing K Z).add
        ((polRing K Z).mul (mk K Z a) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z b))
          ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K b)))))
        ((polRing K Z).mul (mk K Z b) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K a))))
      = (polRing K Z).add ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h))
          ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h))))
          ((polRing K Z).neg ((polRing K Z).mul (mk K Z [M]) ((polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z e))
            ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K e)))))) := by
    rw [FacBez.der_lin K Z h a b e M hh, hh]
    lib_ring
  rw [key, hB]
  lib_ring

/-- **the lifting sequence of a factorization whose Bézout identity holds modulo M.** -/
theorem loc_lift_e (h g1 b e A B E : List R) (r : Nat) (c w w' k l Q M D : R) (hr : g1.length = r)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) (mk K Z b))
      ((polRing K Z).mul (mk K Z [M]) (mk K Z e)))
    (hB : (polRing K Z).add ((polRing K Z).mul (mk K Z A) (mk K Z h)) ((polRing K Z).mul (mk K Z B) (mk K Z (derivP K h)))
      = (polRing K Z).add (mk K Z [D]) ((polRing K Z).mul (mk K Z [M]) (mk K Z E)))
    (hD : D = K.mul c w) (hM : M = K.mul c (K.mul Q (K.mul c l)))
    (hw : K.add (K.mul w' w) (K.mul k l) = K.one) :
    Exists fun a' : PolT K Z => Exists fun b' : PolT K Z => Exists fun d0 : PolT K Z =>
      ∀ n, HenselIter.Inv K Z h r a' b' (polRing K Z).zero c l K.zero (K.mul Q (pw K l n))
        (HenselIter.seqH K Z a' b' (polRing K Z).zero c l Q (g1, mk K Z b, mk K Z e, (polRing K Z).zero, d0) n) := by
  subst hD hM
  have hb := fac_bez_e K Z h (g1 ++ [K.one]) b e A B E _ _ hh hB
  have h0 := FacInit.fac_init K Z h g1 r (mk K Z b) (mk K Z e) _ _ _ c w w' k l Q hr hh hw hb
  have hQ : Q = K.mul Q (pw K l 0) := by
    show Q = K.mul Q K.one
    lib_ring
  exact ⟨_, _, _, HenselIter.hensel_iter K Z h r _ _ _ c l K.zero Q _
    (HenselIter.inv_congr K Z h r _ _ _ c l K.zero Q _ _ hQ h0)⟩

end

end LocLiftE

#print axioms LocLiftE.fac_bez_e
#print axioms LocLiftE.loc_lift_e
