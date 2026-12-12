/-
  lib/CupAssoc.lean — T46 shared library: associativity of a product on cohomology (notation of lib/CochainMap).
    assoc_exact     the two bracketings agree as cochains ⇒ they are cohomologous
    assoc_homotopy  (x·y)·z = x·(y·z) + d(h x y z) on cocycles ⇒ the bracketings are cohomologous
    assoc_cls       with the product well defined on classes (lib/CupDescend.cup_desc), associativity on one set of
                    representatives gives it for any other: [(x·y)·z] = [x'·(y'·z')]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibCupAssoc
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

/-- **Exact associativity gives associativity on classes.** -/
theorem assoc_exact (n p : Nat) (d0 : Nat → Nat → R) (L Rt : Nat → R) (h : VEq n L Rt) :
    CohEq K n p d0 L Rt :=
  (cobd_sub K n p d0).congr _ _ (fun i hi => by
    show K.add (Rt i) (K.neg (Rt i)) = K.add (L i) (K.neg (Rt i)); rw [h i hi])
    (coh_refl K n p d0 Rt)

/-- **Associativity up to a chain homotopy.** -/
theorem assoc_homotopy (n p : Nat) (d0 : Nat → Nat → R) (L Rt hxyz : Nat → R)
    (h : ∀ i, i < n → L i = K.add (Rt i) (mvec (toSemi K) p d0 hxyz i)) :
    CohEq K n p d0 L Rt :=
  ⟨hxyz, fun i hi => by
    show mvec (toSemi K) p d0 hxyz i = K.add (L i) (K.neg (Rt i))
    rw [h i hi]; lib_ring⟩

/-- **Transport along representatives.** -/
theorem assoc_cls (n p : Nat) (d0 : Nat → Nat → R) (L L' Rt Rt' : Nat → R)
    (hL : CohEq K n p d0 L L') (hR : CohEq K n p d0 Rt Rt') (h : CohEq K n p d0 L' Rt') :
    CohEq K n p d0 L Rt :=
  coh_trans K n p d0 (coh_trans K n p d0 hL h) (coh_symm K n p d0 hR)

end LibCupAssoc

#print axioms LibCupAssoc.assoc_exact
#print axioms LibCupAssoc.assoc_homotopy
#print axioms LibCupAssoc.assoc_cls
