/-
  T215. found/Plural — plural logic (Boolos) as a point of the chart: plural
  variables range over inhabited sub-predicates of the domain (the power
  operation Ω^D restricted to inhabited values), with "a is one of xx".
  * plural comprehension: if something is φ, there are some things that are
    exactly the φs;
  * Boolos' translation: monadic second-order quantification over an
    extensional condition reduces to the empty case or a plural quantifier
    (at the classical point, excluded middle as a hypothesis variable) —
    the line to second-order logic (T142);
  * pluralities are exactly the parts of the mereology of inhabited
    predicates, and "one of" is parthood of the singleton — the line to
    mereology (T201).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Mereology

namespace Found

namespace Plural

universe u

variable {D : Type u}

/-- some things: an inhabited predicate -/
structure Pl (D : Type u) where
  among : D → Prop
  ne : ∃ a, among a

/-- a is one of xx -/
def OneOf (a : D) (xx : Pl D) : Prop := xx.among a

/-- plural comprehension -/
theorem compr (φ : D → Prop) (h : ∃ a, φ a) : ∃ xx : Pl D, ∀ a, OneOf a xx ↔ φ a :=
  ⟨⟨φ, h⟩, fun _ => ⟨id, id⟩⟩

/-- an extensional condition on monadic second-order values -/
def Ext (Φ : (D → Prop) → Prop) : Prop :=
  ∀ X Y : D → Prop, (∀ a, X a ↔ Y a) → Φ X → Φ Y

/-- Boolos: monadic second-order ∃ = empty case ∨ plural ∃ -/
theorem boolos_ex (lem : ∀ p : Prop, p ∨ ¬ p) (Φ : (D → Prop) → Prop) (hΦ : Ext Φ) :
    (∃ X, Φ X) ↔ (Φ (fun _ => False) ∨ ∃ xx : Pl D, Φ xx.among) :=
  ⟨fun ⟨X, hX⟩ => (lem (∃ a, X a)).elim
      (fun hi => .inr ⟨⟨X, hi⟩, hX⟩)
      (fun hn => .inl (hΦ X _ (fun a => ⟨fun x => hn ⟨a, x⟩, False.elim⟩) hX)),
   fun h => h.elim (fun e => ⟨_, e⟩) (fun ⟨_, e⟩ => ⟨_, e⟩)⟩

/-- Boolos: monadic second-order ∀ = empty case ∧ plural ∀ -/
theorem boolos_all (lem : ∀ p : Prop, p ∨ ¬ p) (Φ : (D → Prop) → Prop) (hΦ : Ext Φ) :
    (∀ X, Φ X) ↔ (Φ (fun _ => False) ∧ ∀ xx : Pl D, Φ xx.among) :=
  ⟨fun h => ⟨h _, fun xx => h xx.among⟩,
   fun ⟨e, p⟩ X => (lem (∃ a, X a)).elim
      (fun hi => p ⟨X, hi⟩)
      (fun hn => hΦ _ X (fun a => ⟨False.elim, fun x => hn ⟨a, x⟩⟩) e)⟩

/-! ## the line to mereology (T201) -/

/-- a plurality is a part of the mereology of inhabited predicates -/
def toPart (xx : Pl D) : (Mereo.setsM D).E := ⟨xx.among, xx.ne⟩

def ofPart (x : (Mereo.setsM D).E) : Pl D := ⟨x.val, x.property⟩

theorem of_to (xx : Pl D) : ofPart (toPart xx) = xx := rfl

theorem to_of (x : (Mereo.setsM D).E) : toPart (ofPart x) = x := rfl

/-- the single thing a -/
def single (a : D) : Pl D := ⟨fun b => a = b, ⟨a, rfl⟩⟩

/-- "a is one of xx" is parthood of the singleton -/
theorem oneOf_iff_part (a : D) (xx : Pl D) :
    OneOf a xx ↔ (Mereo.setsM D).P (toPart (single a)) (toPart xx) :=
  ⟨fun h _ e => e ▸ h, fun h => h a rfl⟩

/-- inclusion of pluralities is parthood -/
theorem sub_iff_part (xx yy : Pl D) :
    (∀ a, OneOf a xx → OneOf a yy) ↔ (Mereo.setsM D).P (toPart xx) (toPart yy) :=
  ⟨id, id⟩

end Plural

end Found

#print axioms Found.Plural.compr
#print axioms Found.Plural.boolos_ex
#print axioms Found.Plural.boolos_all
#print axioms Found.Plural.of_to
#print axioms Found.Plural.to_of
#print axioms Found.Plural.oneOf_iff_part
#print axioms Found.Plural.sub_iff_part
