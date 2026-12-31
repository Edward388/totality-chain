/-
  T194 (classifying topos), part 77. found/Gt77 — the inverse image
  f*(P) = (P ⊗ F)⁺ of a flat continuous F (P ⊗ F is separated, so one plus
  construction gives a sheaf), functorial in P, and the adjunction
  f* ⊣ f_*: maps (P ⊗ F)⁺ → Q correspond to maps P → Hom(F(-), Q).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt76

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical') (hC : ContF J K F)

def invObj (P : (ShCat J).Ob) : (ShCat K).Ob :=
  ⟨Plus K (TensP K F P.1 hF), plus_sheaf K (TensP K F P.1 hF) Kc (tensP_sep K F P.1 hF)⟩

def invMap {P P' : (ShCat J).Ob} (π : (ShCat J).Hom P P') : (ShCat K).Hom (invObj J K F hF Kc P) (invObj J K F hF Kc P') :=
  extN K (TensP K F P.1 hF) (Plus K (TensP K F P'.1 hF)) (invObj J K F hF Kc P').2
    (compN (tensMap K F hF π) (eta K (TensP K F P'.1 hF))) Kc

theorem invMap_unit {P P' : (ShCat J).Ob} (π : (ShCat J).Hom P P') {c : D.Ob} (t : Tri K F P.1 c) :
    PEq K (TensP K F P'.1 hF) ((invMap J K F hF Kc π).app c (etaE K (TensP K F P.1 hF) t))
      (etaE K (TensP K F P'.1 hF) ⟨t.A, π.app t.A t.p, t.x⟩) :=
  ext_unit K (TensP K F P.1 hF) (Plus K (TensP K F P'.1 hF)) (invObj J K F hF Kc P').2 _ Kc c t

/-- the inverse image functor -/
def InvF : EFun (ShCat J) (ShCat K) where
  obj P := invObj J K F hF Kc P
  map π := invMap J K F hF Kc π
  map_resp {P P'} {π π'} h := ext_uniq K (TensP K F P.1 hF) (Plus K (TensP K F P'.1 hF)) (invObj J K F hF Kc P').2 _ _
    (fun c t => peq_trans K _ (invMap_unit J K F hF Kc π t) (peq_trans K _
      ((eta K (TensP K F P'.1 hF)).app_eqv c (cov_mono K (K.top c) (fun _ g _ => ⟨t.A, C.id t.A, C.id t.A,
        (F.obj t.A).1.map g t.x, F.map_id t.A _ _, F.map_id t.A _ _, P'.1.map_eqv (C.id t.A) (h t.A t.p)⟩)))
      (peq_symm K _ (invMap_unit J K F hF Kc π' t))))
  map_id P := ext_uniq K (TensP K F P.1 hF) (Plus K (TensP K F P.1 hF)) (invObj J K F hF Kc P).2 _ _
    (fun _ t => peq_trans K _ (invMap_unit J K F hF Kc _ t) (peq_refl K _ _))
  map_comp {P _ P''} π π' := ext_uniq K (TensP K F P.1 hF) (Plus K (TensP K F P''.1 hF)) (invObj J K F hF Kc P'').2 _ _
    (fun c t => peq_trans K _ (invMap_unit J K F hF Kc _ t) (peq_symm K _ (peq_trans K _
      ((invMap J K F hF Kc π').app_eqv c (invMap_unit J K F hF Kc π t)) (invMap_unit J K F hF Kc π' _))))

/-- maps out of f*(P) give maps into f_*(Q) -/
def phiD {P : (ShCat J).Ob} {Q : (ShCat K).Ob} (β : (ShCat K).Hom (invObj J K F hF Kc P) Q) :
    (ShCat J).Hom P ((DirF J K F hF Kc hC).obj Q) where
  app A p := ⟨fun c x => β.app c (etaE K (TensP K F P.1 hF) ⟨A, p, x⟩),
    fun c {_ _} h => β.app_eqv c ((eta K (TensP K F P.1 hF)).app_eqv c (cov_mono K (K.top c) (fun _ g _ =>
      ⟨A, C.id A, C.id A, (F.obj A).1.map g _, F.map_id A _ _, ((F.obj A).1.obj _).trans (F.map_id A _ _)
        ((F.obj A).1.map_eqv g h), (P.1.obj A).refl _⟩))),
    fun f x => (Q.1.obj _).trans (β.app_eqv _ ((eta K (TensP K F P.1 hF)).nat f ⟨A, p, x⟩)) (β.nat f _)⟩
  app_eqv A {_ _} h c x := β.app_eqv c ((eta K (TensP K F P.1 hF)).app_eqv c (cov_mono K (K.top c) (fun _ g _ =>
    ⟨A, C.id A, C.id A, (F.obj A).1.map g x, F.map_id A _ _, F.map_id A _ _, P.1.map_eqv (C.id A) h⟩)))
  nat {B _} u _ c y := β.app_eqv c ((eta K (TensP K F P.1 hF)).app_eqv c (cov_mono K (K.top c) (fun _ g _ =>
    ⟨B, C.id B, u, (F.obj B).1.map g y, F.map_id B _ _, (F.map u).nat g y, P.1.map_id B _⟩)))

/-- maps into f_*(Q) give maps out of f*(P) -/
def psiD {P : (ShCat J).Ob} {Q : (ShCat K).Ob} (α : (ShCat J).Hom P ((DirF J K F hF Kc hC).obj Q)) :
    (ShCat K).Hom (invObj J K F hF Kc P) Q :=
  extN K (TensP K F P.1 hF) Q.1 Q.2 (tensTo K F hF Q α) Kc

/-- the adjunction f* ⊣ f_* -/
def adjD : Adj (InvF J K F hF Kc) (DirF J K F hF Kc hC) where
  phi β := phiD J K F hF Kc hC β
  psi α := psiD J K F hF Kc hC α
  phi_resp h _ _ c _ := h c _
  psi_resp {P Q} {α α'} h := ext_uniq K (TensP K F P.1 hF) Q.1 Q.2 _ _ (fun c t =>
    (Q.1.obj c).trans (ext_unit K (TensP K F P.1 hF) Q.1 Q.2 (tensTo K F hF Q α) Kc c t)
      ((Q.1.obj c).trans (h t.A t.p c t.x) ((Q.1.obj c).symm (ext_unit K (TensP K F P.1 hF) Q.1 Q.2 (tensTo K F hF Q α') Kc c t))))
  phi_psi {P Q} α A p c x := ext_unit K (TensP K F P.1 hF) Q.1 Q.2 (tensTo K F hF Q α) Kc c ⟨A, p, x⟩
  psi_phi {P Q} β := ext_uniq K (TensP K F P.1 hF) Q.1 Q.2 _ _ (fun c t =>
    ext_unit K (TensP K F P.1 hF) Q.1 Q.2 (tensTo K F hF Q (phiD J K F hF Kc hC β)) Kc c t)
  nat_l π β A p c x := β.app_eqv c (invMap_unit J K F hF Kc π ⟨A, p, x⟩)
  nat_r {_ _ Q'} _ _ _ _ _ _ := (Q'.1.obj _).refl _

end Gt

end Found

#print axioms Found.Gt.InvF
#print axioms Found.Gt.phiD
#print axioms Found.Gt.adjD
#print axioms Found.Gt.invMap_unit
