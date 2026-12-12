/-
  T147. found/SEAR — Shulman's SEAR (sets, elements, relations) as a point:
  sets = setoids of the core, relations = ≈-respecting binary predicates.
  * Relational comprehension: every respecting predicate on X × Y is a
    relation.
  * Tabulation: every relation is tabulated by a set (the subobject of the
    product, core op 3) with two projections that are jointly monic.
  * Power sets: relations from X to 1 ↔ points of the core's power X ⇒ Ω.
  SEAR ↔ ETCS ↔ ZFC (bounded) are the known equivalences (lines T107, T209).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Core

namespace Found

namespace SEAR

open Core

universe u

structure Rel (X Y : Setd.{u}) where
  R : X.car → Y.car → Prop
  resp : ∀ {x x' y y'}, X.eqv x x' → Y.eqv y y' → R x y → R x' y'

/-- tabulation: the set of related pairs -/
def tab {X Y : Setd.{u}} (r : Rel X Y) : Setd.{u} := Core.subU (prodS X Y) (fun p => r.R p.1 p.2)

def p1 {X Y : Setd.{u}} (r : Rel X Y) : SHom (tab r) X := ⟨fun p => p.val.1, fun h => h.1⟩
def p2 {X Y : Setd.{u}} (r : Rel X Y) : SHom (tab r) Y := ⟨fun p => p.val.2, fun h => h.2⟩

theorem tab_spec {X Y : Setd.{u}} (r : Rel X Y) (x : X.car) (y : Y.car) :
    r.R x y ↔ ∃ t : (tab r).car, X.eqv ((p1 r).fn t) x ∧ Y.eqv ((p2 r).fn t) y :=
  ⟨fun h => ⟨⟨(x, y), h⟩, X.refl x, Y.refl y⟩,
   fun ⟨t, e1, e2⟩ => r.resp e1 e2 t.property⟩

/-- the projections are jointly monic -/
theorem jointly_monic {X Y : Setd.{u}} (r : Rel X Y) (s t : (tab r).car)
    (h1 : X.eqv ((p1 r).fn s) ((p1 r).fn t)) (h2 : Y.eqv ((p2 r).fn s) ((p2 r).fn t)) :
    (tab r).eqv s t := ⟨h1, h2⟩

/-- relations to the one-point set are points of the power set -/
def toPower {X : Setd.{u}} (r : Rel X (unitS.{u})) : (power X).car :=
  ⟨fun x => ⟨r.R x PUnit.unit⟩, fun e => ⟨r.resp e trivial, r.resp (X.symm e) trivial⟩⟩

theorem toPower_spec {X : Setd.{u}} (r : Rel X (unitS.{u})) (x : X.car) :
    ((toPower r).fn x).down ↔ r.R x PUnit.unit := Iff.rfl

end SEAR

end Found

#print axioms Found.SEAR.tab_spec
#print axioms Found.SEAR.jointly_monic
#print axioms Found.SEAR.toPower_spec
