/-
  T180. found/Dialectica — Gödel's Dialectica interpretation as a point:
  de Paiva's Dialectica category Dial is an instance of the category
  parameter (setoid homs, pointwise).
  * Objects (U, X, α ⊆ U × X): a formula ∃u ∀x α(u, x) in Dialectica form.
  * Morphisms (f : U → V, F : U → Y → X) with α(u, F u y) → β(f u, y):
    exactly the Dialectica translation of implication (∃f,F ∀u,y).
  * Dial is an E-category; it is a model of linear logic (cited), the line
    Dialectica ↔ linear logic (T68); modified realizability is the
    analogous construction with realizers (T96).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Base

namespace Found

namespace Dial

universe u

structure Obj where
  U : Type u
  X : Type u
  α : U → X → Prop

structure Hom (A B : Obj.{u}) where
  f : A.U → B.U
  F : A.U → B.X → A.X
  cond : ∀ u y, A.α u (F u y) → B.α (f u) y

def Dial : ECat.{u + 1, u} where
  Ob := Obj.{u}
  Hom := Hom
  heq h k := (∀ u, h.f u = k.f u) ∧ ∀ u y, h.F u y = k.F u y
  hrefl _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  hsymm h := ⟨fun u => (h.1 u).symm, fun u y => (h.2 u y).symm⟩
  htrans h k := ⟨fun u => (h.1 u).trans (k.1 u), fun u y => (h.2 u y).trans (k.2 u y)⟩
  id _ := ⟨fun u => u, fun _ x => x, fun _ _ h => h⟩
  comp h k := ⟨fun u => k.f (h.f u), fun u z => h.F u (k.F (h.f u) z),
    fun u z a => k.cond (h.f u) z (h.cond u (k.F (h.f u) z) a)⟩
  comp_resp {_ _ _ h h' k k'} e e' :=
    ⟨fun u => (congrArg k.f (e.1 u)).trans (e'.1 (h'.f u)),
     fun u z => (congrArg (h.F u) ((congrArg (fun v => k.F v z) (e.1 u)).trans (e'.2 (h'.f u) z))).trans
       (e.2 u (k'.F (h'.f u) z))⟩
  id_comp _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  comp_id _ := ⟨fun _ => rfl, fun _ _ => rfl⟩
  assoc _ _ _ := ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- the Dialectica reading of a morphism: ∃ f F, ∀ u y, α(u, F u y) → β(f u, y) -/
theorem hom_is_dialectica (A B : Obj.{u}) :
    Nonempty (Hom A B) ↔ ∃ (f : A.U → B.U) (F : A.U → B.X → A.X), ∀ u y, A.α u (F u y) → B.α (f u) y :=
  ⟨fun ⟨h⟩ => ⟨h.f, h.F, h.cond⟩, fun ⟨f, F, c⟩ => ⟨⟨f, F, c⟩⟩⟩

end Dial

end Found

#print axioms Found.Dial.Dial
#print axioms Found.Dial.hom_is_dialectica
