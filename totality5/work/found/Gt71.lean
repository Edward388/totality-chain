/-
  T194 (classifying topos), part 71. found/Gt71 — jointly epimorphic
  families of representables in a subcanonical site: the arrows of a
  covering sieve, and all elements of a sheaf (Yoneda); left adjoints
  preserve jointly epimorphic families.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt70

namespace Found

namespace Gt

open Sh

/-- jointly epimorphic family in any E-category -/
def JEpiC {C : ECat.{u, v}} {I : Type} {P : I → C.Ob} {Q : C.Ob} (α : (i : I) → C.Hom (P i) Q) : Prop :=
  ∀ (R : C.Ob) (β γ : C.Hom Q R), (∀ i, C.heq (C.comp (α i) β) (C.comp (α i) γ)) → C.heq β γ

theorem adj_jepi {C : ECat.{u, v}} {D : ECat.{u', v'}} {L : EFun C D} {R : EFun D C} (ad : Adj L R)
    {I : Type} {P : I → C.Ob} {Q : C.Ob} (α : (i : I) → C.Hom (P i) Q) (h : JEpiC α) :
    JEpiC (fun i => L.map (α i)) := fun _ β γ hβγ =>
  D.htrans (D.hsymm (ad.psi_phi β)) (D.htrans (ad.psi_resp (h _ (ad.phi β) (ad.phi γ) (fun i =>
    C.htrans (C.hsymm (ad.nat_l (α i) β)) (C.htrans (ad.phi_resp (hβγ i)) (ad.nat_l (α i) γ))))) (ad.psi_phi γ))

variable {C : ECat.{0, 0}} (J : GTop C)

/-- postcomposition with u -/
def yoM {A B : C.Ob} (u : C.Hom B A) : PNat (yo C B) (yo C A) where
  app _ g := C.comp g u
  app_eqv _ {_ _} h := C.comp_resp h (C.hrefl u)
  nat f g := C.assoc f g u

/-- the map from a representable classifying an element -/
def yoEl {P : Psh.{0, 0, 0} C} {E : C.Ob} (p : (P.obj E).car) : PNat (yo C E) P where
  app _ g := P.map g p
  app_eqv _ {_ _} h := P.map_resp p h
  nat f g := P.map_comp f g p

variable (hsub : ∀ A, IsSheaf J (yo C A))

/-- the arrows of a covering sieve are jointly epimorphic -/
theorem cov_jepi {A : C.Ob} (S : Sieve C A) (hS : J.cov S) :
    JEpiC (C := ShCat J) (I := Σ' (B : C.Ob) (u : C.Hom B A), S.S u) (P := fun i => ⟨yo C i.1, hsub _⟩)
      (Q := ⟨yo C A, hsub A⟩) (fun i => yoM i.2.1) := by
  intro R β γ h
  have hb : (R.1.obj A).eqv (β.app A (C.id A)) (γ.app A (C.id A)) :=
    sheaf_sep J R.1 R.2 A S hS _ _ (fun B u hu => (R.1.obj B).trans ((R.1.obj B).symm (β.nat u (C.id A)))
      ((R.1.obj B).trans (β.app_eqv B (C.comp_id u)) ((R.1.obj B).trans
        ((R.1.obj B).trans (β.app_eqv B (C.hsymm (C.id_comp u))) (h ⟨B, u, hu⟩ B (C.id B)))
        ((R.1.obj B).trans (γ.app_eqv B (C.id_comp u)) ((R.1.obj B).trans (γ.app_eqv B (C.hsymm (C.comp_id u)))
          (γ.nat u (C.id A)))))))
  intro E g
  exact (R.1.obj E).trans (β.app_eqv E (C.hsymm (C.comp_id g))) ((R.1.obj E).trans (β.nat g (C.id A))
    ((R.1.obj E).trans (R.1.map_eqv g hb) ((R.1.obj E).trans ((R.1.obj E).symm (γ.nat g (C.id A)))
      (γ.app_eqv E (C.comp_id g)))))

/-- all elements of a sheaf are jointly epimorphic -/
theorem all_jepi (P : (ShCat J).Ob) :
    JEpiC (C := ShCat J) (I := Σ' (E : C.Ob), (P.1.obj E).car) (P := fun i => ⟨yo C i.1, hsub _⟩) (Q := P)
      (fun i => yoEl i.2) := fun R β γ h c x =>
  (R.1.obj c).trans (β.app_eqv c ((P.1.obj c).symm (P.1.map_id c x)))
    ((R.1.obj c).trans (h ⟨c, x⟩ c (C.id c)) (γ.app_eqv c (P.1.map_id c x)))

end Gt

end Found

#print axioms Found.Gt.adj_jepi
#print axioms Found.Gt.cov_jepi
#print axioms Found.Gt.all_jepi
