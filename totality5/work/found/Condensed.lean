/-
  T202. found/Condensed — condensed (and pyknotic) sets as a point, at the
  level reachable without topology: a condensed set is a presheaf on
  profinite sets sending finite disjoint unions to products (plus a descent
  condition for surjections, cited).
  * For any type X, S ↦ (S → X) sends S ⊕ T to the product: the setoid
    isomorphism (S ⊕ T → X) ≅ (S → X) × (T → X), pointwise (no funext),
    and the empty union to the point.
  Profinite sets, the descent condition and the comparison with
  topological spaces are cited.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Core

namespace Found

namespace Cond2

open Core

def funS (S X : Type) : Setd.{0} := ⟨S → X, fun f g => ∀ s, f s = g s, fun _ _ => rfl,
  fun h s => (h s).symm, fun h k s => (h s).trans (k s)⟩

def split {S T X : Type} : SHom (funS (S ⊕ T) X) (prodS (funS S X) (funS T X)) :=
  ⟨fun f => (fun s => f (.inl s), fun t => f (.inr t)), fun h => ⟨fun _ => h _, fun _ => h _⟩⟩

def join {S T X : Type} : SHom (prodS (funS S X) (funS T X)) (funS (S ⊕ T) X) :=
  ⟨fun p u => match u with | .inl s => p.1 s | .inr t => p.2 t,
   fun h u => match u with | .inl s => h.1 s | .inr t => h.2 t⟩

theorem sum_to_product (S T X : Type) : Iso' (funS (S ⊕ T) X) (prodS (funS S X) (funS T X)) :=
  ⟨split, join, fun _ u => match u with | .inl _ => rfl | .inr _ => rfl,
   fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem empty_to_point (X : Type) : Iso' (funS Empty X) unitS :=
  ⟨⟨fun _ => PUnit.unit, fun _ => trivial⟩, ⟨(fun _ (e : Empty) => nomatch e), (fun _ (e : Empty) => nomatch e)⟩,
   (fun _ (e : Empty) => nomatch e), (fun _ => trivial)⟩

end Cond2

end Found

#print axioms Found.Cond2.sum_to_product
#print axioms Found.Cond2.empty_to_point
