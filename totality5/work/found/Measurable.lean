/-
  T188 line. found/Measurable — a specific large cardinal as a condition on
  a type κ, in the classical point: κ is measurable when it carries a
  κ-complete nonprincipal ultrafilter.  Theorem: then every subset smaller
  than κ has measure zero, and κ is regular in the cardinal sense (fewer
  than κ sets, each smaller than κ, never cover κ).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFParams

namespace Found

namespace Meas

open CP NFP

variable (K : Classical') (κ : Type)

structure Measure where
  mem : (κ → Prop) → Prop
  up : ∀ {A B : κ → Prop}, (∀ x, A x → B x) → mem A → mem B
  inter : ∀ {A B : κ → Prop}, mem A → mem B → mem (fun x => A x ∧ B x)
  proper : ¬ mem (fun _ => False)
  ultra : ∀ A, mem A ∨ mem (fun x => ¬ A x)
  /-- κ-completeness: intersections of fewer than κ members are members -/
  complete : ∀ (I : Type) (A : I → κ → Prop), Smaller I κ → (∀ i, mem (A i)) → mem (fun x => ∀ i, A i x)
  /-- nonprincipal -/
  nonprincipal : ∀ x, ¬ mem (fun y => y = x)

variable {κ} (U : Measure κ)

/-- small sets have measure zero -/
theorem small_null (S : κ → Prop) (hS : Smaller {x // S x} κ) : ¬ U.mem S := fun hm => by
  have hc : U.mem (fun y => ∀ i : {x // S x}, ¬ (y = i.val)) :=
    U.complete _ (fun i y => ¬ (y = i.val)) hS (fun i => (U.ultra (fun y => y = i.val)).elim
      (fun h => (U.nonprincipal i.val h).elim) id)
  exact U.proper (U.up (fun y h => h.2 ⟨y, h.1⟩ rfl) (U.inter hm hc))

include K U in
/-- a measurable cardinal is regular: fewer than κ small sets never cover κ -/
theorem regular (I : Type) (hI : Smaller I κ) (A : I → κ → Prop) (hA : ∀ i, Smaller {x // A i x} κ) :
    ∃ x, ∀ i, ¬ A i x := by
  have hc : U.mem (fun x => ∀ i, ¬ A i x) :=
    U.complete I (fun i x => ¬ A i x) hI (fun i => (U.ultra (A i)).elim (fun h => (small_null U (A i) (hA i) h).elim) id)
  exact dne K _ (fun hn => U.proper (U.up (fun x hx => hn ⟨x, hx⟩) hc))

end Meas

end Found

#print axioms Found.Meas.small_null
#print axioms Found.Meas.regular
