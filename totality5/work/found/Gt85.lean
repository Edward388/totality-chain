/-
  T194 (classifying topos), part 85. found/Gt85 — Diaconescu round trip on
  geometric morphisms: for a geometric morphism f over a subcanonical
  site, f_*(Q)(A) ≅ Hom(f*(y A), Q) (adjunction and Yoneda), naturally in
  A: the direct image of f agrees with that of the geometric morphism of
  the functor f* ∘ y.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt84

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (hsub : ∀ A, IsSheaf J (yo C A)) {D : ECat.{0, 0}} (K : GTop D)
  (f : Geom J K) (Q : (ShCat K).Ob)

/-- the element of f_* Q at A as a map out of y A -/
def elMap {A : C.Ob} (q : ((f.dir.obj Q).1.obj A).car) : (ShCat J).Hom ((yoE J hsub).obj A) (f.dir.obj Q) := yoEl q

def dirTo : PNat (f.dir.obj Q).1 (DirP K (Ff J hsub K f) Q) where
  app _ q := f.adj.psi (elMap J hsub K f Q q)
  app_eqv _ {_ _} h := f.adj.psi_resp (fun _ g => (f.dir.obj Q).1.map_eqv g h)
  nat {A' A} u q := by
    let CJ := ShCat J
    let CK := ShCat K
    let yu : CJ.Hom ((yoE J hsub).obj A') ((yoE J hsub).obj A) := (yoE J hsub).map u
    have e1 : CJ.heq (elMap J hsub K f Q ((f.dir.obj Q).1.map u q)) (CJ.comp yu (elMap J hsub K f Q q)) :=
      fun E g => ((f.dir.obj Q).1.obj E).symm ((f.dir.obj Q).1.map_comp g u q)
    have e2 : CJ.heq (CJ.comp yu (elMap J hsub K f Q q)) (CJ.comp yu (f.adj.phi (f.adj.psi (elMap J hsub K f Q q)))) :=
      CJ.comp_resp (CJ.hrefl yu) (CJ.hsymm (f.adj.phi_psi _))
    have e3 : CJ.heq (CJ.comp yu (f.adj.phi (f.adj.psi (elMap J hsub K f Q q))))
        (f.adj.phi (CK.comp (f.inv.map yu) (f.adj.psi (elMap J hsub K f Q q)))) :=
      CJ.hsymm (f.adj.nat_l yu _)
    have e4 := f.adj.psi_resp (CJ.htrans e1 (CJ.htrans e2 e3))
    exact CK.htrans e4 (f.adj.psi_phi _)

def dirFrom : PNat (DirP K (Ff J hsub K f) Q) (f.dir.obj Q).1 where
  app A β := (f.adj.phi β).app A (C.id A)
  app_eqv A {_ _} h := f.adj.phi_resp h A (C.id A)
  nat {A' A} u β := by
    let CJ := ShCat J
    have e := f.adj.nat_l ((yoE J hsub).map u) β A' (C.id A')
    refine ((f.dir.obj Q).1.obj A').trans e ?_
    show ((f.dir.obj Q).1.obj A').eqv ((f.adj.phi β).app A' (C.comp (C.id A') u)) _
    exact ((f.dir.obj Q).1.obj A').trans ((f.adj.phi β).app_eqv A' (C.htrans (C.id_comp u) (C.hsymm (C.comp_id u))))
      ((f.adj.phi β).nat u (C.id A))

theorem dir_from_to {A : C.Ob} (q : ((f.dir.obj Q).1.obj A).car) :
    ((f.dir.obj Q).1.obj A).eqv ((dirFrom J hsub K f Q).app A ((dirTo J hsub K f Q).app A q)) q :=
  ((f.dir.obj Q).1.obj A).trans (f.adj.phi_psi (elMap J hsub K f Q q) A (C.id A)) ((f.dir.obj Q).1.map_id A q)

theorem dir_to_from {A : C.Ob} (β : ((DirP K (Ff J hsub K f) Q).obj A).car) :
    ((DirP K (Ff J hsub K f) Q).obj A).eqv ((dirTo J hsub K f Q).app A ((dirFrom J hsub K f Q).app A β)) β := by
  have e : (ShCat J).heq (elMap J hsub K f Q ((f.adj.phi β).app A (C.id A))) (f.adj.phi β) := fun E g =>
    ((f.dir.obj Q).1.obj E).trans ((f.dir.obj Q).1.obj E |>.symm ((f.adj.phi β).nat g (C.id A)))
      ((f.adj.phi β).app_eqv E (C.comp_id g))
  exact (ShCat K).htrans (f.adj.psi_resp e) (f.adj.psi_phi β)

end Gt

end Found

#print axioms Found.Gt.dirTo
#print axioms Found.Gt.dirFrom
#print axioms Found.Gt.dir_from_to
#print axioms Found.Gt.dir_to_from
