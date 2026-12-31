/-
  T194 (classifying topos), part 83. found/Gt83 — Diaconescu, second
  half, assembled: the inverse image of a flat continuous F preserves
  equalizers (the local lifts to Eq(α, β) ⊗ F glue), so (f*, f_*) is a
  left exact geometric morphism Sh(D, K) → Sh(C, J).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt82

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} {D : ECat.{0, 0}} (J : GTop C) (K : GTop D) (F : EFun C (ShCat K)) (hF : FlatF K F)
  (Kc : CP.Classical') (hC : ContF J K F)

section Q

variable {P Q : Psh.{0, 0, 0} C} (α β : PNat P Q)

theorem locEq_ev {c : D.Ob} {s s' : Tri K F (eqP α β) c} (h : LocEq K F P (evTri K F α β s) (evTri K F α β s')) :
    LocEq K F (eqP α β) s s' :=
  cov_mono K h (fun _ _ ⟨E, u, v, z, h1, h2, h3⟩ => ⟨E, u, v, z, h1, h2, h3⟩)

variable {c : D.Ob} (x : PElt K (TensP K F P hF) c)

def EqzW {d : D.Ob} {g : D.Hom d c} (hg : (EqzR K F hF α β x).S g) (s : Tri K F (eqP α β) d) : Prop :=
  LocEq K F P (evTri K F α β s) (x.m.x g (match hg with | ⟨hx, _, _⟩ => hx))

theorem eqzW_ex {d : D.Ob} {g : D.Hom d c} (hg : (EqzR K F hF α β x).S g) : ∃ s, EqzW K F hF α β x hg s :=
  match hg with
  | ⟨hx, s, h⟩ => ⟨s, locEq_trans K F P hF h (x.m.resp hx _ (D.hrefl g))⟩

def pickEq {d : D.Ob} {g : D.Hom d c} (hg : (EqzR K F hF α β x).S g) : Tri K F (eqP α β) d :=
  Kc.ch (EqzW K F hF α β x hg) (eqzW_ex K F hF α β x hg)

theorem pickEq_spec {d : D.Ob} {g : D.Hom d c} (hg : (EqzR K F hF α β x).S g) :
    EqzW K F hF α β x hg (pickEq K F hF Kc α β x hg) :=
  Kc.ch_spec (EqzW K F hF α β x hg) (eqzW_ex K F hF α β x hg)

def eqMF : MFam (TensP K F (eqP α β) hF) (EqzR K F hF α β x) where
  x _ hg := pickEq K F hF Kc α β x hg
  resp {_} {_ _} hg hg' e := locEq_ev K F α β (locEq_trans K F P hF (pickEq_spec K F hF Kc α β x hg)
    (locEq_trans K F P hF (x.m.resp _ _ e) (locEq_symm K F P (pickEq_spec K F hF Kc α β x hg'))))
  compat g hg k := locEq_ev K F α β (locEq_trans K F P hF (pickEq_spec K F hF Kc α β x _)
    (locEq_trans K F P hF (x.m.compat g _ k) ((TensP K F P hF).map_eqv k
      (locEq_symm K F P (pickEq_spec K F hF Kc α β x hg)))))

end Q

/-- the geometric morphism of a flat continuous functor -/
def geomD : Geom J K where
  inv := InvF J K F hF Kc
  dir := DirF J K F hF Kc hC
  adj := adjD J K F hF Kc hC
  term_iso := inv_term J K F hF Kc
  prod_iso := inv_prod J K F hF Kc

theorem geomD_eq : EqPres J K (geomD J K F hF Kc hC) := by
  intro P Q α β c x h
  let hP := plus_sheaf K (TensP K F P.1 hF) Kc (tensP_sep K F P.1 hF)
  have hcov := eqzR_cov J K F hF Kc P Q α β x h
  let w : PElt K (TensP K F (eqP α β) hF) c := ⟨EqzR K F hF α β x, hcov, eqMF K F hF Kc α β x⟩
  refine ⟨w, sheaf_sep K _ hP c _ hcov _ _ (fun d g hg => ?_)⟩
  exact peq_trans K _ (extA_spec K (TensP K F (eqP α β) hF) (Plus K (TensP K F P.1 hF)) hP
      (compN (tensMap K F hF (evN α β)) (eta K (TensP K F P.1 hF))) Kc w d g hg)
    (peq_trans K _ ((eta K (TensP K F P.1 hF)).app_eqv d (pickEq_spec K F hF Kc α β x hg))
      (peq_symm K _ (res_eta K x g _)))

end Gt

end Found

#print axioms Found.Gt.eqMF
#print axioms Found.Gt.geomD
#print axioms Found.Gt.geomD_eq
#print axioms Found.Gt.locEq_ev
#print axioms Found.Gt.eqzW_ex
#print axioms Found.Gt.pickEq_spec
