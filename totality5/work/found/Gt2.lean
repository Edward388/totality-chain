/-
  T194 (classifying topos), part 2. found/Gt2 — the plus construction for a
  presheaf of setoids on a site: elements of P⁺(c) are matching families on
  covering sieves of c, identified when they agree on a common covering
  sieve; restriction pulls sieves back. P⁺ is a presheaf of setoids and
  there is a natural map P → P⁺ (restrictions along the maximal sieve).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt1

namespace Found

namespace Gt

open Sh

variable {C : ECat.{0, 0}} (J : GTop C) (P : Psh.{0, 0, 0} C)

structure PElt (c : C.Ob) where
  S : Sieve C c
  cov : J.cov S
  m : MFam P S

def PEq {c : C.Ob} (a b : PElt J P c) : Prop :=
  ∃ R : Sieve C c, J.cov R ∧ (∀ d (f : C.Hom d c), R.S f → a.S.S f ∧ b.S.S f) ∧
    ∀ d (f : C.Hom d c) (ha : a.S.S f) (hb : b.S.S f), R.S f → (P.obj d).eqv (a.m.x f ha) (b.m.x f hb)

theorem peq_refl {c : C.Ob} (a : PElt J P c) : PEq J P a a :=
  ⟨a.S, a.cov, fun _ _ h => ⟨h, h⟩, fun _ f ha hb _ => a.m.resp ha hb (C.hrefl f)⟩

theorem peq_symm {c : C.Ob} {a b : PElt J P c} (h : PEq J P a b) : PEq J P b a :=
  match h with
  | ⟨R, hR, inc, e⟩ => ⟨R, hR, fun d f r => ⟨(inc d f r).2, (inc d f r).1⟩,
      fun d f hb ha r => (P.obj d).symm (e d f ha hb r)⟩

theorem peq_trans {c : C.Ob} {a b e : PElt J P c} (h1 : PEq J P a b) (h2 : PEq J P b e) : PEq J P a e :=
  match h1, h2 with
  | ⟨R1, hR1, inc1, e1⟩, ⟨R2, hR2, inc2, e2⟩ =>
    ⟨meetS R1 R2, cov_meet J hR1 hR2, fun d f r => ⟨(inc1 d f r.1).1, (inc2 d f r.2).2⟩,
     fun d f ha he r => (P.obj d).trans (e1 d f ha (inc1 d f r.1).2 r.1) (e2 d f (inc1 d f r.1).2 he r.2)⟩

/-- restriction of a matching family along g -/
def resM {c c' : C.Ob} (g : C.Hom c' c) {S : Sieve C c} (m : MFam P S) : MFam P (pullS g S) where
  x := fun f hf => m.x (C.comp f g) hf
  resp := fun hf hf' e => m.resp hf hf' (C.lcong e g)
  compat := fun f hf h => (P.obj _).trans (m.resp _ _ (C.assoc h f g)) (m.compat (C.comp f g) hf h)

def resE {c c' : C.Ob} (g : C.Hom c' c) (a : PElt J P c) : PElt J P c' :=
  ⟨pullS g a.S, J.pull g a.cov, resM P g a.m⟩

def PlusObj (c : C.Ob) : Setd.{0} := ⟨PElt J P c, PEq J P, peq_refl J P, peq_symm J P, peq_trans J P⟩

theorem plus_map_eqv {c c' : C.Ob} (g : C.Hom c' c) {a b : PElt J P c} (h : PEq J P a b) :
    PEq J P (resE J P g a) (resE J P g b) :=
  match h with
  | ⟨R, hR, inc, e⟩ => ⟨pullS g R, J.pull g hR, fun d f r => inc d (C.comp f g) r,
      fun d f ha hb r => e d (C.comp f g) ha hb r⟩

theorem plus_map_resp {c c' : C.Ob} {g g' : C.Hom c' c} (a : PElt J P c) (e : C.heq g g') :
    PEq J P (resE J P g a) (resE J P g' a) :=
  ⟨pullS g a.S, J.pull g a.cov, fun _ f r => ⟨r, a.S.resp (C.rcong f e) r⟩,
    fun _ f ha hb _ => a.m.resp ha hb (C.rcong f e)⟩

theorem plus_map_id {c : C.Ob} (a : PElt J P c) : PEq J P (resE J P (C.id c) a) a :=
  ⟨a.S, a.cov, fun _ f r => ⟨a.S.resp (C.hsymm (C.comp_id f)) r, r⟩,
    fun _ f ha hb _ => a.m.resp ha hb (C.comp_id f)⟩

theorem plus_map_comp {c1 c2 c3 : C.Ob} (f : C.Hom c1 c2) (g : C.Hom c2 c3) (a : PElt J P c3) :
    PEq J P (resE J P (C.comp f g) a) (resE J P f (resE J P g a)) :=
  ⟨pullS (C.comp f g) a.S, J.pull _ a.cov,
    fun _ h r => ⟨r, a.S.resp (C.hsymm (C.assoc h f g)) r⟩,
    fun _ h ha hb _ => a.m.resp ha hb (C.hsymm (C.assoc h f g))⟩

/-- the presheaf P⁺ -/
def Plus : Psh.{0, 0, 0} C where
  obj c := PlusObj J P c
  map g a := resE J P g a
  map_eqv {_ _} g {_ _} h := plus_map_eqv J P g h
  map_resp a e := plus_map_resp J P a e
  map_id _ a := plus_map_id J P a
  map_comp f g a := plus_map_comp J P f g a

/-- the unit P → P⁺ -/
def etaM {c : C.Ob} (x : (P.obj c).car) : MFam P (maxS c) where
  x := fun f _ => P.map f x
  resp := fun _ _ e => P.map_resp x e
  compat := fun f _ g => P.map_comp g f x

def etaE {c : C.Ob} (x : (P.obj c).car) : PElt J P c := ⟨maxS c, J.top c, etaM P x⟩

def eta : PNat P (Plus J P) where
  app _ x := etaE J P x
  app_eqv _ {_ _} h := ⟨maxS _, J.top _, fun _ _ _ => ⟨trivial, trivial⟩, fun _ f _ _ _ => P.map_eqv f h⟩
  nat f x := ⟨maxS _, J.top _, fun _ _ _ => ⟨trivial, trivial⟩, fun _ g _ _ _ => (P.obj _).symm (P.map_comp g f x)⟩

end Gt

end Found

#print axioms Found.Gt.peq_trans
#print axioms Found.Gt.Plus
#print axioms Found.Gt.eta
#print axioms Found.Gt.peq_refl
#print axioms Found.Gt.peq_symm
#print axioms Found.Gt.plus_map_eqv
#print axioms Found.Gt.plus_map_resp
#print axioms Found.Gt.plus_map_id
#print axioms Found.Gt.plus_map_comp
