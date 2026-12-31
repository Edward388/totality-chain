/-
  T106 (b), slice N3c(ii). found/Omega1Sub — in the classical point, every
  uncountable subset S of ω₁ has size ω₁: the increasing enumeration of S
  (transfinite recursion along ω₁; each step takes an element of S above
  the countably many earlier values, which are bounded by cofinality, and S
  is unbounded since bounded sets are countable) is an injection ω₁ ↪ S.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.BethStages

namespace Found

namespace W1Sub

open CP WO Card W1 BethS

variable (K : Classical') (S : W1 K → Prop) (hS : ¬ Countable {x // S x})

theorem lt_le {a b c : PN} (h : Lt' K a b) (h' : Le K b c) : Lt' K a c :=
  ⟨le_trans K h.1 h', fun hca => h.2 (le_trans K h' hca)⟩

theorem lt_irrefl (a : PN) : ¬ Lt' K a a := fun h => h.2 h.1

include hS in
/-- S is unbounded in ω₁ -/
theorem unbounded (b : W1 K) : ∃ t, S t ∧ Le K b.val t.val :=
  dne K _ (fun hn => hS (match upto_countable K b with
    | ⟨f, hf⟩ =>
      have hle : ∀ t : {x // S x}, Le K t.val.val b.val := fun t =>
        (le_total K t.val.val b.val).elim id (fun h => (hn ⟨t.val, t.property, h⟩).elim)
      ⟨fun t => f ⟨t.val, hle t⟩, fun x y e => by
        have := congrArg Subtype.val (hf _ _ e)
        cases x with
        | mk x hx => cases y with
          | mk y hy => cases this; rfl⟩))

def Spec (α : W1 K) (rec : ∀ β, Lt K β α → {x // S x}) (s : {x // S x}) : Prop :=
  ∀ β h, Lt K (rec β h).val s.val

include hS in
theorem spec_ex (α : W1 K) (rec : ∀ β, Lt K β α → {x // S x}) : ∃ s, Spec K S α rec s :=
  match bounded K {β // Lt K β α} (seg_countable K α) (fun i => (rec i.val i.property).val) with
  | ⟨b, hb⟩ => match unbounded K S hS b with
    | ⟨t, ht, hle⟩ => ⟨⟨t, ht⟩, fun β h => lt_le K (hb ⟨β, h⟩) hle⟩

/-- the increasing enumeration of S -/
def g : W1 K → {x // S x} :=
  (wfW K).fix (fun α rec => K.ch (Spec K S α rec) (spec_ex K S hS α rec))

theorem g_spec (α : W1 K) : ∀ β, Lt K β α → Lt K (g K S hS β).val (g K S hS α).val := by
  have e : g K S hS α = K.ch (Spec K S α (fun β _ => g K S hS β)) (spec_ex K S hS α (fun β _ => g K S hS β)) :=
    (wfW K).fix_eq _ α
  rw [e]
  exact K.ch_spec (Spec K S α (fun β _ => g K S hS β)) (spec_ex K S hS α (fun β _ => g K S hS β))

theorem g_inj : Inj (g K S hS) := fun a b e => dne K _ (fun ne => by
  rcases le_total K a.val b.val with h | h
  · have hl : Lt K a b := ⟨h, fun h' => ne (sub_eq K (le_antisymm K _ _ h h'))⟩
    have := g_spec K S hS b a hl
    rw [e] at this
    exact lt_irrefl K _ this
  · have hl : Lt K b a := ⟨h, fun h' => ne (sub_eq K (le_antisymm K _ _ h' h))⟩
    have := g_spec K S hS a b hl
    rw [e] at this
    exact lt_irrefl K _ this)

include hS in
/-- every uncountable subset of ω₁ has size ω₁ -/
theorem omega1_sub : ∃ f : W1 K → {x // S x}, Inj f := ⟨g K S hS, g_inj K S hS⟩

end W1Sub

end Found

#print axioms Found.W1Sub.unbounded
#print axioms Found.W1Sub.g_spec
#print axioms Found.W1Sub.g_inj
#print axioms Found.W1Sub.omega1_sub
#print axioms Found.W1Sub.lt_le
#print axioms Found.W1Sub.lt_irrefl
#print axioms Found.W1Sub.spec_ex
