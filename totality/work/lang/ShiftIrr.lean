/-
  lang/ShiftIrr — shifting back an irreducible factor (LGL P2d-0, T4, Tr19b). Over a commutative ring with a zero
  test, let Cm_q(P) = mk (P ∘ q) (lang/CompHom) on polRing. Then
      Cm_q(P P') = Cm_q(P) Cm_q(P'),  Cm_q(1) = 1,                                              (cm_mul, cm_one)
      Cm_[−t,1](Cm_[t,1](P)) = P,  Cm_[t,1](Cm_[−t,1](P)) = P,                                 (cm_back, cm_fwd)
  and for g with g(x − t) = D W and D irreducible (lib/IrrDomain), D(x + t) is irreducible and divides g:
      Irr D  ⇒  Irr (Cm_[t,1] D),   g = Cm_[t,1](D) · Cm_[t,1](W).                              (irr_shift, dvd_shift)
    cm_congr, cm_mul, cm_one, cm_back, cm_fwd, irr_shift, dvd_shift
  Lean 4 core plus lang/CompHom, lang/ShiftPoly and lib/IrrDomain; proofs by hand (lib_ring), no axioms.
-/
import lang.CompHom
import lang.ShiftPoly
import lib.IrrDomain

namespace ShiftIrr

open DetChain
open LibPolyComp (compP)
open Found.Mot57 (Ext ext_symm)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)

variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- Cm_q(P) = mk (P ∘ q). -/
def Cm (q : List R) (P : PolT K Z) : PolT K Z := mk K Z (compP K q P.1)

theorem cm_congr (q l : List R) : Cm K Z q (mk K Z l) = mk K Z (compP K q l) :=
  mk_eq K Z _ _ (ShiftPoly.comp_congr K q _ _ (ext_mk K Z l))

theorem cm_mul (q : List R) (P P' : PolT K Z) :
    Cm K Z q ((polRing K Z).mul P P') = (polRing K Z).mul (Cm K Z q P) (Cm K Z q P') :=
  (cm_congr K Z q _).trans (CompHom.comp_mul K Z q P'.1 P.1)

theorem cm_one (q : List R) : Cm K Z q (polRing K Z).one = (polRing K Z).one :=
  (cm_congr K Z q [K.one]).trans (CompHom.comp_single K Z q K.one)

theorem cm_back (t : R) (P : PolT K Z) : Cm K Z [K.neg t, K.one] (Cm K Z [t, K.one] P) = P :=
  (cm_congr K Z [K.neg t, K.one] (compP K [t, K.one] P.1)).trans ((CompHom.comp_inv K Z [K.neg t, K.one] [t, K.one]
    (CompHom.shift_x K Z (K.neg t) t (by lib_ring)) P.1).trans (mk_val K Z P))

theorem cm_fwd (t : R) (P : PolT K Z) : Cm K Z [t, K.one] (Cm K Z [K.neg t, K.one] P) = P :=
  (cm_congr K Z [t, K.one] (compP K [K.neg t, K.one] P.1)).trans ((CompHom.comp_inv K Z [t, K.one] [K.neg t, K.one]
    (CompHom.shift_x K Z t (K.neg t) (by lib_ring)) P.1).trans (mk_val K Z P))

/-- **an irreducible factor stays irreducible after the shift x ↦ x + t.** -/
theorem irr_shift (t : R) (D : PolT K Z) (hD : LibIrrDomain.Irr (polRing K Z) D) :
    LibIrrDomain.Irr (polRing K Z) (Cm K Z [t, K.one] D) := fun a b hab => by
  have e : D = (polRing K Z).mul (Cm K Z [K.neg t, K.one] a) (Cm K Z [K.neg t, K.one] b) := by
    rw [← cm_mul, ← hab, cm_back]
  have back : ∀ x : PolT K Z, LibIrrDomain.Unit' (polRing K Z) (Cm K Z [K.neg t, K.one] x) →
      LibIrrDomain.Unit' (polRing K Z) x := fun x hx => by
    obtain ⟨w, hw⟩ := hx
    refine ⟨Cm K Z [t, K.one] w, ?_⟩
    have e2 := congrArg (Cm K Z [t, K.one]) hw
    rw [cm_mul, cm_fwd, cm_one] at e2
    exact e2
  cases hD _ _ e with
  | inl ha => exact Or.inl (back a ha)
  | inr hb => exact Or.inr (back b hb)

/-- **g = D(x + t) · W(x + t) when g(x − t) = D W.** -/
theorem dvd_shift (t : R) (g D W : PolT K Z)
    (h : Cm K Z [K.neg t, K.one] g = (polRing K Z).mul D W) :
    g = (polRing K Z).mul (Cm K Z [t, K.one] D) (Cm K Z [t, K.one] W) := by
  rw [← cm_mul, ← h, cm_fwd]

end ShiftIrr

#print axioms ShiftIrr.cm_congr
#print axioms ShiftIrr.cm_mul
#print axioms ShiftIrr.cm_one
#print axioms ShiftIrr.cm_back
#print axioms ShiftIrr.cm_fwd
#print axioms ShiftIrr.irr_shift
#print axioms ShiftIrr.dvd_shift
