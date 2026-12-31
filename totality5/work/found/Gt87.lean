/-
  T194 (classifying topos), part 87. found/Gt87 — the round-trip
  isomorphisms as natural isomorphisms of functors: f*(y −) ≅ F for the
  geometric morphism of a flat continuous F, and F ≅ F_{N_F} for the model
  of F; isomorphic functors have isomorphic direct images.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt86

namespace Found

namespace Gt

open Sh

section D1

variable {C : ECat.{0, 0}} (J : GTop C) (hsub : ∀ A, IsSheaf J (yo C A)) {D : ECat.{0, 0}} (K : GTop D)
  (F : EFun C (ShCat K)) (hF : FlatF K F) (Kc : CP.Classical') (hC : ContF J K F)

theorem toT_nat {A B : C.Ob} (u : C.Hom A B) {c : D.Ob} (y : ((F.obj A).1.obj c).car) :
    PEq K (TensP K F (yo C B) hF) (((Ff J hsub K (geomD J K F hF Kc hC)).map u).app c ((toT K F hF A).app c y))
      ((toT K F hF B).app c ((F.map u).app c y)) :=
  peq_trans K _ (invMap_unit J K F hF Kc (P := (yoE J hsub).obj A) (P' := (yoE J hsub).obj B) (yoM u) ⟨A, C.id A, y⟩)
    ((eta K (TensP K F (yo C B) hF)).app_eqv c (locEq_symm K F (yo C B) (to_nat K F A u y)))

/-- f*(y −) ≅ F for the geometric morphism of F -/
def fiso_geomD : FIso (Ff J hsub K (geomD J K F hF Kc hC)) F where
  to A := fromT K F hF Kc A
  fr A := toT K F hF A
  tf A _ x := from_to K F hF Kc A x
  ft A _ a := to_from K F hF Kc A a
  nat {A B} u c a := ((F.obj B).1.obj c).trans
    ((fromT K F hF Kc B).app_eqv c (((Ff J hsub K (geomD J K F hF Kc hC)).map u).app_eqv c
      (peq_symm K _ (to_from K F hF Kc A a))))
    (((F.obj B).1.obj c).trans ((fromT K F hF Kc B).app_eqv c (toT_nat J hsub K F hF Kc hC u _))
      (from_to K F hF Kc B _))

end D1

section D2

variable (T : Seq → Prop) {D : ECat.{0, 0}} (K : GTop D) (F : EFun (SynCat T) (ShCat K)) (Kc : CP.Classical')
  (hF : FlatF K F) (hC : ContF (JTc T Kc) K F) (hT : ∀ σ, T σ → ∃ k, FVg k σ.lhs ∧ FVg k σ.rhs)

/-- F ≅ F_{N_F} -/
def fiso_fnf : FIso F (FN (NFModel T K F Kc hF hC hT) Kc (nf_inh T K F Kc hF hC hT)) where
  to A := tauN T K F Kc hF hC hT A
  fr A := tauInv T K F Kc hF hC hT A
  tf A _ t := tau_inv_r T K F Kc hF hC hT A t
  ft A _ x := tau_inv_l T K F Kc hF hC hT A x
  nat u _ x := ((FP _ _).obj _).symm (tau_nat T K F Kc hF hC hT u x)

end D2

/-- isomorphic functors have isomorphic direct images -/
def dirP_fiso {C D : ECat.{0, 0}} (K : GTop D) {F G : EFun C (ShCat K)} (φ : FIso F G) (Q : (ShCat K).Ob) :
    PNat (DirP K G Q) (DirP K F Q) where
  app A α := compN (φ.to A) α
  app_eqv _ {_ _} h c _ := h c _
  nat {_ B} u α c x := α.app_eqv c (((G.obj B).1.obj c).symm (φ.nat u c x))

theorem dirP_fiso_inv {C D : ECat.{0, 0}} (K : GTop D) {F G : EFun C (ShCat K)} (φ : FIso F G) (Q : (ShCat K).Ob)
    {A : C.Ob} (α : ((DirP K G Q).obj A).car) :
    ((DirP K G Q).obj A).eqv ((dirP_fiso K φ.symm Q).app A ((dirP_fiso K φ Q).app A α)) α :=
  fun c x => α.app_eqv c (φ.tf A c x)

end Gt

end Found

#print axioms Found.Gt.fiso_geomD
#print axioms Found.Gt.fiso_fnf
#print axioms Found.Gt.dirP_fiso
#print axioms Found.Gt.dirP_fiso_inv
#print axioms Found.Gt.toT_nat
