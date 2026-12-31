/-
  T194 (classifying topos), part 88. found/Gt88 — the classifying topos of
  a geometric theory T (sequents in finite contexts; models inhabited):
  B[T] = Sh(C_T, J_T). For every site (D, K):
  * a left exact geometric morphism f : Sh(D, K) → B[T] gives an
    inhabited T-model N_f, whose carrier is f*(U), the inverse image of
    the carrier of the universal model;
  * an inhabited T-model N gives a left exact geometric morphism f_N;
  * N_{f_N} ≅ N, and f_{N_f} has the same direct image as f (up to
    natural isomorphism).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt87

namespace Found

namespace Gt

open Sh

variable (T : Seq → Prop) (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs) (Kc : CP.Classical')

/-- the model of a left exact geometric morphism into B[T] -/
def modelOfGeom {D : ECat.{0, 0}} {K : GTop D} (f : Geom (JTc T Kc) K) (hE : EqPres (JTc T Kc) K f) : SModel T :=
  NFModel T K (Ff (JTc T Kc) (yo_sheaf T Kc) K f) Kc (ff_flat (JTc T Kc) (yo_sheaf T Kc) K f hE)
    (ff_cont (JTc T Kc) (yo_sheaf T Kc) K f) hT

/-- the geometric morphism of an inhabited model -/
def geomOfModel (N : SModel T) (hI : Inh N) : Geom (JTc T Kc) N.K :=
  geomD (JTc T Kc) N.K (FN N Kc hI) (fn_flat N Kc hI) Kc (fn_cont N Kc hI)

theorem geomOfModel_lex (N : SModel T) (hI : Inh N) : EqPres (JTc T Kc) N.K (geomOfModel T Kc N hI) :=
  geomD_eq (JTc T Kc) N.K (FN N Kc hI) (fn_flat N Kc hI) Kc (fn_cont N Kc hI)

/-- the carrier of N_f is f*(U) -/
theorem modelOfGeom_carrier {D : ECat.{0, 0}} {K : GTop D} (f : Geom (JTc T Kc) K) (hE : EqPres (JTc T Kc) K f) :
    (modelOfGeom T hT Kc f hE).M.P = (f.inv.obj ⟨(UStr T).P, yo_sheaf T Kc U1⟩).1 := rfl

/-- N_{f_N} ≅ N -/
def model_roundtrip (N : SModel T) (hI : Inh N) :
    SIso (modelOfGeom T hT Kc (geomOfModel T Kc N hI) (geomOfModel_lex T Kc N hI)).M N.M :=
  SIso.trans (nf_fiso T N.K (fiso_geomD (JTc T Kc) (yo_sheaf T Kc) N.K (FN N Kc hI) (fn_flat N Kc hI) Kc
    (fn_cont N Kc hI))) (nfn_iso N Kc hI)

section G

variable {D : ECat.{0, 0}} {K : GTop D} (f : Geom (JTc T Kc) K) (hE : EqPres (JTc T Kc) K f) (Q : (ShCat K).Ob)

/-- f_* Q → (f_{N_f})_* Q -/
def dirForth : PNat (f.dir.obj Q).1
    ((geomOfModel T Kc (modelOfGeom T hT Kc f hE) (nf_inh T K _ Kc _ _ hT)).dir.obj Q).1 :=
  compN (dirTo (JTc T Kc) (yo_sheaf T Kc) K f Q)
    (dirP_fiso K (fiso_fnf T K (Ff (JTc T Kc) (yo_sheaf T Kc) K f) Kc (ff_flat (JTc T Kc) (yo_sheaf T Kc) K f hE)
      (ff_cont (JTc T Kc) (yo_sheaf T Kc) K f) hT).symm Q)

/-- (f_{N_f})_* Q → f_* Q -/
def dirBack : PNat ((geomOfModel T Kc (modelOfGeom T hT Kc f hE) (nf_inh T K _ Kc _ _ hT)).dir.obj Q).1
    (f.dir.obj Q).1 :=
  compN (dirP_fiso K (fiso_fnf T K (Ff (JTc T Kc) (yo_sheaf T Kc) K f) Kc (ff_flat (JTc T Kc) (yo_sheaf T Kc) K f hE)
      (ff_cont (JTc T Kc) (yo_sheaf T Kc) K f) hT) Q)
    (dirFrom (JTc T Kc) (yo_sheaf T Kc) K f Q)

theorem dir_back_forth {A : SObj} (q : ((f.dir.obj Q).1.obj A).car) :
    ((f.dir.obj Q).1.obj A).eqv ((dirBack T hT Kc f hE Q).app A ((dirForth T hT Kc f hE Q).app A q)) q :=
  ((f.dir.obj Q).1.obj A).trans ((dirFrom (JTc T Kc) (yo_sheaf T Kc) K f Q).app_eqv A
    (dirP_fiso_inv K (fiso_fnf T K _ Kc (ff_flat (JTc T Kc) (yo_sheaf T Kc) K f hE)
      (ff_cont (JTc T Kc) (yo_sheaf T Kc) K f) hT).symm Q _))
    (dir_from_to (JTc T Kc) (yo_sheaf T Kc) K f Q q)

theorem dir_forth_back {A : SObj}
    (β : (((geomOfModel T Kc (modelOfGeom T hT Kc f hE) (nf_inh T K _ Kc _ _ hT)).dir.obj Q).1.obj A).car) :
    (((geomOfModel T Kc (modelOfGeom T hT Kc f hE) (nf_inh T K _ Kc _ _ hT)).dir.obj Q).1.obj A).eqv
      ((dirForth T hT Kc f hE Q).app A ((dirBack T hT Kc f hE Q).app A β)) β := fun c x =>
  (Q.1.obj c).trans (dir_to_from (JTc T Kc) (yo_sheaf T Kc) K f Q _ c _)
    (dirP_fiso_inv K (fiso_fnf T K _ Kc (ff_flat (JTc T Kc) (yo_sheaf T Kc) K f hE)
      (ff_cont (JTc T Kc) (yo_sheaf T Kc) K f) hT) Q β c x)

end G

/-- the classifying topos of T -/
theorem classifying_topos :
    (∀ {D : ECat.{0, 0}} {K : GTop D} (f : Geom (JTc T Kc) K) (hE : EqPres (JTc T Kc) K f),
      Inh (modelOfGeom T hT Kc f hE)) ∧
    (∀ (N : SModel T) (hI : Inh N), EqPres (JTc T Kc) N.K (geomOfModel T Kc N hI) ∧
      Nonempty (SIso (modelOfGeom T hT Kc (geomOfModel T Kc N hI) (geomOfModel_lex T Kc N hI)).M N.M)) ∧
    (∀ {D : ECat.{0, 0}} {K : GTop D} (f : Geom (JTc T Kc) K) (hE : EqPres (JTc T Kc) K f) (Q : (ShCat K).Ob)
      (A : SObj), (∀ q, ((f.dir.obj Q).1.obj A).eqv ((dirBack T hT Kc f hE Q).app A ((dirForth T hT Kc f hE Q).app A q)) q) ∧
      ∀ β, (((geomOfModel T Kc (modelOfGeom T hT Kc f hE) (nf_inh T K _ Kc _ _ hT)).dir.obj Q).1.obj A).eqv
        ((dirForth T hT Kc f hE Q).app A ((dirBack T hT Kc f hE Q).app A β)) β) :=
  ⟨fun _ _ => nf_inh T _ _ Kc _ _ hT,
   fun N hI => ⟨geomOfModel_lex T Kc N hI, ⟨model_roundtrip T hT Kc N hI⟩⟩,
   fun f hE Q _ => ⟨fun q => dir_back_forth T hT Kc f hE Q q, fun β => dir_forth_back T hT Kc f hE Q β⟩⟩

end Gt

end Found

#print axioms Found.Gt.model_roundtrip
#print axioms Found.Gt.dir_back_forth
#print axioms Found.Gt.dir_forth_back
#print axioms Found.Gt.classifying_topos
#print axioms Found.Gt.geomOfModel_lex
#print axioms Found.Gt.modelOfGeom_carrier
