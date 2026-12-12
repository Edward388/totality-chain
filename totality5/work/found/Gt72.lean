/-
  T194 (classifying topos), part 72. found/Gt72 — Diaconescu, first half:
  a left exact geometric morphism f : Sh(D, K) → Sh(C, J) over a
  subcanonical site gives the functor f* ∘ y : C → Sh(D, K), which is
  continuous (covering sieves are jointly epimorphic, f* preserves that,
  and jointly epimorphic families of sheaves are locally surjective) and
  flat (f* preserves the terminal object, products and equalizers, each
  covered by representables).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt71

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (hsub : ∀ A, IsSheaf J (yo C A))

/-- the Yoneda embedding into sheaves -/
def yoE : EFun C (ShCat J) where
  obj A := ⟨yo C A, hsub A⟩
  map u := yoM u
  map_resp h _ g := C.comp_resp (C.hrefl g) h
  map_id _ _ g := C.comp_id g
  map_comp _ _ _ h := C.hsymm (C.assoc h _ _)

/-- the inclusion of an equalizer -/
def evN {F G : Psh.{0, 0, 0} C} (α β : PNat F G) : PNat (eqP α β) F where
  app _ x := evE x
  app_eqv _ {_ _} h := h
  nat _ _ := (F.obj _).refl _

variable {D : ECat.{0, 0}} (K : GTop D)

/-- f* preserves equalizers (elementwise) -/
def EqPres (f : Geom J K) : Prop :=
  ∀ (P Q : (ShCat J).Ob) (α β : (ShCat J).Hom P Q) (c : D.Ob) (x : ((f.inv.obj P).1.obj c).car),
    ((f.inv.obj Q).1.obj c).eqv ((f.inv.map α).app c x) ((f.inv.map β).app c x) →
    ∃ w : ((f.inv.obj ⟨eqP α β, eqP_sheaf J P.2 Q.2 α β⟩).1.obj c).car,
      ((f.inv.obj P).1.obj c).eqv ((f.inv.map (C := ShCat J) (a := ⟨eqP α β, eqP_sheaf J P.2 Q.2 α β⟩) (b := P) (evN α β)).app c w) x

/-- the functor of a geometric morphism -/
def Ff (f : Geom J K) : EFun C (ShCat K) := EFun.compF (yoE J hsub) f.inv

theorem ff_cont (f : Geom J K) : ContF J K (Ff J hsub K f) := fun A S hS c x => by
  have je := adj_jepi f.adj _ (cov_jepi J hsub S hS)
  exact cov_mono K (jepi_loc K _ je x) (fun _ _ ⟨i, y, hy⟩ => ⟨i.1, i.2.1, i.2.2, y, hy⟩)

theorem ff_ne (f : Geom J K) (c : D.Ob) : K.cov (NeS K (Ff J hsub K f) c) := by
  match f.term_iso with
  | ⟨g, _⟩ =>
  have je := adj_jepi f.adj _ (all_jepi J hsub (shTerminal J).one)
  exact cov_mono K (jepi_loc K _ je (g.app c PUnit.unit)) (fun _ _ ⟨i, y, _⟩ => ⟨i.1, y, trivial⟩)

theorem ff_pair (f : Geom J K) {A B : C.Ob} {c : D.Ob} (x : (((Ff J hsub K f).obj A).1.obj c).car)
    (y : (((Ff J hsub K f).obj B).1.obj c).car) : K.cov (PairS K (Ff J hsub K f) x y) := by
  let Pr := shProduct J ((yoE J hsub).obj A) ((yoE J hsub).obj B)
  match f.prod_iso ((yoE J hsub).obj A) ((yoE J hsub).obj B) with
  | ⟨g, hg⟩ =>
  let w := g.app c (x, y)
  have hw := hg c (x, y)
  have je := adj_jepi f.adj _ (all_jepi J hsub Pr.P)
  refine cov_mono K (jepi_loc K _ je w) (fun d g' ⟨i, z, hz⟩ => ⟨i.1, i.2.1, i.2.2, z, ?_, ?_⟩)
  · have e1 : (ShCat J).heq (a := (yoE J hsub).obj i.1) (b := (yoE J hsub).obj A) (yoM (C := C) i.2.1)
        ((ShCat J).comp (a := (yoE J hsub).obj i.1) (b := Pr.P) (yoEl (P := Pr.P.1) i.2) Pr.p1) :=
      fun _ _ => C.hrefl _
    exact ((f.inv.obj _).1.obj d).trans (f.inv.map_resp e1 d z) ((((f.inv.obj _).1.obj d)).trans
      (f.inv.map_comp _ _ d z) (((f.inv.obj _).1.obj d).trans ((f.inv.map Pr.p1).app_eqv d hz)
        (((f.inv.obj _).1.obj d).trans ((f.inv.map Pr.p1).nat g' w) ((f.inv.obj _).1.map_eqv g' hw.1))))
  · have e2 : (ShCat J).heq (a := (yoE J hsub).obj i.1) (b := (yoE J hsub).obj B) (yoM (C := C) i.2.2)
        ((ShCat J).comp (a := (yoE J hsub).obj i.1) (b := Pr.P) (yoEl (P := Pr.P.1) i.2) Pr.p2) :=
      fun _ _ => C.hrefl _
    exact ((f.inv.obj _).1.obj d).trans (f.inv.map_resp e2 d z) ((((f.inv.obj _).1.obj d)).trans
      (f.inv.map_comp _ _ d z) (((f.inv.obj _).1.obj d).trans ((f.inv.map Pr.p2).app_eqv d hz)
        (((f.inv.obj _).1.obj d).trans ((f.inv.map Pr.p2).nat g' w) ((f.inv.obj _).1.map_eqv g' hw.2))))

theorem ff_eqz (f : Geom J K) (hE : EqPres J K f) {A B : C.Ob} (u v : C.Hom A B) {c : D.Ob}
    (x : (((Ff J hsub K f).obj A).1.obj c).car)
    (h : (((Ff J hsub K f).obj B).1.obj c).eqv (((Ff J hsub K f).map u).app c x) (((Ff J hsub K f).map v).app c x)) :
    K.cov (EqzS K (Ff J hsub K f) u v x) := by
  let Eq : (ShCat J).Ob := ⟨eqP (yoM (C := C) u) (yoM v), eqP_sheaf J (hsub A) (hsub B) _ _⟩
  match hE ((yoE J hsub).obj A) ((yoE J hsub).obj B) (yoM u) (yoM v) c x h with
  | ⟨w, hw⟩ =>
  have je := adj_jepi f.adj _ (all_jepi J hsub Eq)
  refine cov_mono K (jepi_loc K _ je w) (fun d g' ⟨i, z, hz⟩ => ⟨i.1, evE i.2, z, evP i.2, ?_⟩)
  have e1 : (ShCat J).heq (a := (yoE J hsub).obj i.1) (b := (yoE J hsub).obj A) (yoM (C := C) (evE i.2))
      ((ShCat J).comp (a := (yoE J hsub).obj i.1) (b := Eq) (c := (yoE J hsub).obj A) (yoEl (P := Eq.1) i.2)
        (evN (yoM u) (yoM v))) :=
    fun _ _ => C.hrefl _
  exact ((f.inv.obj _).1.obj d).trans (f.inv.map_resp e1 d z) ((((f.inv.obj _).1.obj d)).trans
    (f.inv.map_comp _ _ d z) (((f.inv.obj _).1.obj d).trans ((f.inv.map (a := Eq) (b := (yoE J hsub).obj A) (evN (yoM u) (yoM v))).app_eqv d hz)
      (((f.inv.obj _).1.obj d).trans ((f.inv.map (a := Eq) (b := (yoE J hsub).obj A) (evN (yoM u) (yoM v))).nat g' w) ((f.inv.obj _).1.map_eqv g' hw))))

theorem ff_flat (f : Geom J K) (hE : EqPres J K f) : FlatF K (Ff J hsub K f) :=
  ⟨ff_ne J hsub K f, fun x y => ff_pair J hsub K f x y, fun u v _ x h => ff_eqz J hsub K f hE u v x h⟩

end Gt

end Found

#print axioms Found.Gt.yoE
#print axioms Found.Gt.ff_cont
#print axioms Found.Gt.ff_ne
#print axioms Found.Gt.ff_pair
#print axioms Found.Gt.ff_eqz
#print axioms Found.Gt.ff_flat
