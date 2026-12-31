/-
  T194 (classifying topos), part 8. found/Gt8 — the category Sh(C, J) of
  sheaves of setoids on a site (natural maps up to pointwise equality),
  with a terminal sheaf and binary products computed pointwise.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt7

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C)

def idN (P : Psh.{0, 0, 0} C) : PNat P P where
  app _ x := x
  app_eqv _ {_ _} h := h
  nat _ _ := (P.obj _).refl _

def compN {P Q R : Psh.{0, 0, 0} C} (α : PNat P Q) (β : PNat Q R) : PNat P R where
  app c x := β.app c (α.app c x)
  app_eqv c {_ _} h := β.app_eqv c (α.app_eqv c h)
  nat f x := (R.obj _).trans (β.app_eqv _ (α.nat f x)) (β.nat f (α.app _ x))

def ShCat : ECat.{1, 0} where
  Ob := {P : Psh.{0, 0, 0} C // IsSheaf J P}
  Hom F G := PNat F.1 G.1
  heq {_ G} α β := ∀ c x, (G.1.obj c).eqv (α.app c x) (β.app c x)
  hrefl _ _ _ := (Setd.refl _ _)
  hsymm h c x := Setd.symm _ (h c x)
  htrans h k c x := Setd.trans _ (h c x) (k c x)
  id F := idN F.1
  comp α β := compN α β
  comp_resp {_ _ _} {_ f' g _} h k c x := Setd.trans _ (g.app_eqv c (h c x)) (k c (f'.app c x))
  id_comp _ _ _ := Setd.refl _ _
  comp_id _ _ _ := Setd.refl _ _
  assoc _ _ _ _ _ := Setd.refl _ _

/-! ## terminal sheaf -/

def oneP : Psh.{0, 0, 0} C where
  obj _ := ⟨PUnit, fun _ _ => True, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  map _ _ := PUnit.unit
  map_eqv {_ _} _ {_ _} _ := trivial
  map_resp _ _ := trivial
  map_id _ _ := trivial
  map_comp _ _ _ := trivial

theorem oneP_sheaf : IsSheaf J (oneP (C := C)) := fun _ _ _ _ => ⟨⟨PUnit.unit, fun _ _ _ => trivial⟩, fun _ _ _ _ => trivial⟩

def shTerminal : Terminal (ShCat J) where
  one := ⟨oneP, oneP_sheaf J⟩
  bang _ := ⟨fun _ _ => PUnit.unit, fun _ {_ _} _ => trivial, fun _ _ => trivial⟩
  uniq _ _ _ := trivial

/-! ## binary products -/

def prodP (F G : Psh.{0, 0, 0} C) : Psh.{0, 0, 0} C where
  obj c := ⟨(F.obj c).car × (G.obj c).car, fun x y => (F.obj c).eqv x.1 y.1 ∧ (G.obj c).eqv x.2 y.2,
    fun _ => ⟨(F.obj c).refl _, (G.obj c).refl _⟩, fun h => ⟨(F.obj c).symm h.1, (G.obj c).symm h.2⟩,
    fun h k => ⟨(F.obj c).trans h.1 k.1, (G.obj c).trans h.2 k.2⟩⟩
  map f x := (F.map f x.1, G.map f x.2)
  map_eqv {_ _} f {_ _} h := ⟨F.map_eqv f h.1, G.map_eqv f h.2⟩
  map_resp x e := ⟨F.map_resp x.1 e, G.map_resp x.2 e⟩
  map_id _ x := ⟨F.map_id _ x.1, G.map_id _ x.2⟩
  map_comp f g x := ⟨F.map_comp f g x.1, G.map_comp f g x.2⟩

def fstM {F G : Psh.{0, 0, 0} C} {c : C.Ob} {S : Sieve C c} (m : MFam (prodP F G) S) : MFam F S where
  x f hf := (m.x f hf).1
  resp hf hf' e := (m.resp hf hf' e).1
  compat f hf g := (m.compat f hf g).1

def sndM {F G : Psh.{0, 0, 0} C} {c : C.Ob} {S : Sieve C c} (m : MFam (prodP F G) S) : MFam G S where
  x f hf := (m.x f hf).2
  resp hf hf' e := (m.resp hf hf' e).2
  compat f hf g := (m.compat f hf g).2

theorem prodP_sheaf {F G : Psh.{0, 0, 0} C} (hF : IsSheaf J F) (hG : IsSheaf J G) : IsSheaf J (prodP F G) :=
  fun c S hS m => match (hF c S hS (fstM m)).1, (hG c S hS (sndM m)).1 with
    | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨⟨(a, b), fun d f hf => ⟨ha d f hf, hb d f hf⟩⟩,
      fun x y hx hy => ⟨(hF c S hS (fstM m)).2 x.1 y.1 (fun d f hf => (hx d f hf).1) (fun d f hf => (hy d f hf).1),
        (hG c S hS (sndM m)).2 x.2 y.2 (fun d f hf => (hx d f hf).2) (fun d f hf => (hy d f hf).2)⟩⟩

def shProduct (F G : (ShCat J).Ob) : Product (ShCat J) F G where
  P := ⟨prodP F.1 G.1, prodP_sheaf J F.2 G.2⟩
  p1 := ⟨fun _ x => x.1, fun _ {_ _} h => h.1, fun _ _ => (F.1.obj _).refl _⟩
  p2 := ⟨fun _ x => x.2, fun _ {_ _} h => h.2, fun _ _ => (G.1.obj _).refl _⟩
  pair α β := ⟨fun c x => (α.app c x, β.app c x), fun c {_ _} h => ⟨α.app_eqv c h, β.app_eqv c h⟩,
    fun f x => ⟨α.nat f x, β.nat f x⟩⟩
  beta1 _ _ _ _ := (F.1.obj _).refl _
  beta2 _ _ _ _ := (G.1.obj _).refl _
  eta _ _ _ := ⟨(F.1.obj _).refl _, (G.1.obj _).refl _⟩
  pair_resp h k c x := ⟨h c x, k c x⟩

end Gt

end Found

#print axioms Found.Gt.ShCat
#print axioms Found.Gt.shTerminal
#print axioms Found.Gt.prodP_sheaf
#print axioms Found.Gt.shProduct
#print axioms Found.Gt.oneP_sheaf
