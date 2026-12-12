/-
  T170. found/ManySorted — many-sorted logic as a point: a family of
  carriers C : S → Type (a parameter); relativization to one sort.
  * Quantifying over a sort = quantifying over the total space Σ s, C s
    relativized by the sort predicate (both directions).
  * Henkin second-order logic (T142) is the two-sorted case: individuals
    and a family D₂ of predicates with an application relation.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace MS

universe u v

variable {S : Type u} (C : S → Type v)

def Tot : Type (max u v) := (s : S) × C s

theorem relativize (s : S) (ψ : Tot C → Prop) :
    (∀ x : C s, ψ ⟨s, x⟩) ↔ (∀ y : Tot C, y.1 = s → ψ y) :=
  ⟨fun h y e => by
     cases y with
     | mk s' x =>
       cases e
       exact h x,
   fun h x => h ⟨s, x⟩ rfl⟩

theorem relativize_ex (s : S) (ψ : Tot C → Prop) :
    (∃ x : C s, ψ ⟨s, x⟩) ↔ (∃ y : Tot C, y.1 = s ∧ ψ y) :=
  ⟨fun ⟨x, h⟩ => ⟨⟨s, x⟩, rfl, h⟩,
   fun ⟨y, e, h⟩ => by
     cases y with
     | mk s' x =>
       cases e
       exact ⟨x, h⟩⟩

/-- Henkin structures as two-sorted structures: individuals, predicate
  objects, and application -/
structure Henkin2 where
  Ind : Type u
  Pr : Type u
  ap : Pr → Ind → Prop

/-- every Henkin second-order domain D₂ ⊆ (A → Prop) is a two-sorted structure -/
def ofD2 {A : Type u} (D2 : (A → Prop) → Prop) : Henkin2.{u} :=
  ⟨A, {P : A → Prop // D2 P}, fun P x => P.val x⟩

theorem ofD2_all {A : Type u} (D2 : (A → Prop) → Prop) (φ : (A → Prop) → Prop) :
    (∀ P, D2 P → φ P) ↔ (∀ P : (ofD2 D2).Pr, φ P.val) :=
  ⟨fun h P => h P.val P.property, fun h P hP => h ⟨P, hP⟩⟩

end MS

end Found

#print axioms Found.MS.relativize
#print axioms Found.MS.relativize_ex
#print axioms Found.MS.ofD2_all
