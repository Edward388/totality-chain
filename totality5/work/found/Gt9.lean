/-
  T194 (classifying topos), part 9. found/Gt9 — equalizers in Sh(C, J)
  (the subpresheaf where two maps agree, a sheaf because amalgamations are
  unique), and geometric morphisms between sheaf categories (first form): an
  adjunction f* ⊣ f_* whose inverse image f* preserves the terminal object
  and binary products (the comparison maps have inverses); preservation of
  equalizers is added with the comparison later.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt8

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C)

/-- the equalizer of two natural maps -/
def eqP {F G : Psh.{0, 0, 0} C} (α β : PNat F G) : Psh.{0, 0, 0} C where
  obj c := ⟨{x : (F.obj c).car // (G.obj c).eqv (α.app c x) (β.app c x)}, fun x y => (F.obj c).eqv x.1 y.1,
    fun x => (F.obj c).refl x.1, fun h => (F.obj c).symm h, fun h k => (F.obj c).trans h k⟩
  map f x := ⟨F.map f x.1, (G.obj _).trans (α.nat f x.1)
    ((G.obj _).trans (G.map_eqv f x.2) ((G.obj _).symm (β.nat f x.1)))⟩
  map_eqv {_ _} f {_ _} h := F.map_eqv f h
  map_resp x e := F.map_resp x.1 e
  map_id _ x := F.map_id _ x.1
  map_comp f g x := F.map_comp f g x.1

def evE {F G : Psh.{0, 0, 0} C} {α β : PNat F G} {c : C.Ob} (x : ((eqP α β).obj c).car) : (F.obj c).car :=
  Subtype.val (p := fun y => (G.obj c).eqv (α.app c y) (β.app c y)) x

theorem evP {F G : Psh.{0, 0, 0} C} {α β : PNat F G} {c : C.Ob} (x : ((eqP α β).obj c).car) :
    (G.obj c).eqv (α.app c (evE x)) (β.app c (evE x)) :=
  Subtype.property (p := fun y => (G.obj c).eqv (α.app c y) (β.app c y)) x

def mkE {F G : Psh.{0, 0, 0} C} {α β : PNat F G} {c : C.Ob} (a : (F.obj c).car)
    (h : (G.obj c).eqv (α.app c a) (β.app c a)) : ((eqP α β).obj c).car := (⟨a, h⟩ : {y // (G.obj c).eqv (α.app c y) (β.app c y)})

theorem eqP_sheaf {F G : Psh.{0, 0, 0} C} (hF : IsSheaf J F) (hG : IsSheaf J G) (α β : PNat F G) :
    IsSheaf J (eqP α β) := fun c S hS m =>
  let m' : MFam F S := ⟨fun f hf => evE (m.x f hf), fun hf hf' e => m.resp hf hf' e, fun f hf g => m.compat f hf g⟩
  match (hF c S hS m').1 with
  | ⟨a, ha⟩ =>
    have agree : (G.obj c).eqv (α.app c a) (β.app c a) := sheaf_sep J G hG c S hS _ _ (fun d f hf =>
      (G.obj d).trans ((G.obj d).symm (α.nat f a)) ((G.obj d).trans (α.app_eqv d (ha d f hf))
        ((G.obj d).trans (evP (m.x f hf)) ((G.obj d).trans ((G.obj d).symm (β.app_eqv d (ha d f hf))) (β.nat f a)))))
    ⟨⟨mkE a agree, fun d f hf => ha d f hf⟩,
     fun x y hx hy => (hF c S hS m').2 (evE x) (evE y) (fun d f hf => hx d f hf) (fun d f hf => hy d f hf)⟩

/-- a geometric morphism Sh(D, K) → Sh(C, J): f* ⊣ f_*, f* preserves the terminal object and binary products -/
structure Geom {D : ECat.{0, 0}} (K : GTop D) where
  inv : EFun (ShCat J) (ShCat K)
  dir : EFun (ShCat K) (ShCat J)
  adj : Adj inv dir
  term_iso : ∃ g : (ShCat K).Hom (shTerminal K).one (inv.obj (shTerminal J).one),
    (ShCat K).heq (ShCat K |>.comp g ((shTerminal K).bang _)) ((ShCat K).id _)
  prod_iso : ∀ F G : (ShCat J).Ob, ∃ g : (ShCat K).Hom (shProduct K (inv.obj F) (inv.obj G)).P (inv.obj (shProduct J F G).P),
    (ShCat K).heq (ShCat K |>.comp g ((shProduct K (inv.obj F) (inv.obj G)).pair (inv.map (shProduct J F G).p1)
      (inv.map (shProduct J F G).p2))) ((ShCat K).id _)

end Gt

end Found

#print axioms Found.Gt.eqP_sheaf
#print axioms Found.Gt.evP
