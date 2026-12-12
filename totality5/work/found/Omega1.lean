/-
  T106 (b), slice N3c(i). found/Omega1 — ω₁ in the classical point: in the
  Zermelo well-order of P(ℕ) = (ℕ → Prop), the elements whose initial
  segment is countable form a type W1 that is uncountable, while each of
  its proper initial segments is countable (the defining property of ω₁).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NFParams

namespace Found

namespace W1

open CP WO Card NFP

variable (K : Classical')

abbrev PN := Nat → Prop

def Seg (x : PN) : Type := {y : PN // Lt' K y x}

def Countable (A : Type) : Prop := ∃ f : A → Nat, Inj f

def W1 : Type := {x : PN // Countable (Seg K x)}

/-- each proper initial segment of W1 is countable -/
theorem seg_countable (x : W1 K) : Countable {y : W1 K // Lt' K y.val x.val} :=
  match x.property with
  | ⟨f, hf⟩ => ⟨fun y => f ⟨y.val.val, y.property⟩, fun a b e => by
      have := hf _ _ e
      cases a with
      | mk a ha => cases b with
        | mk b hb => cases a with
          | mk a' ha' => cases b with
            | mk b' hb' =>
              have : a' = b' := congrArg Subtype.val this
              subst this
              rfl⟩

include K in
/-- W1 is uncountable -/
theorem uncountable : ¬ Countable (W1 K) := fun ⟨g, hg⟩ => by
  rcases K.lem (∃ z : PN, ¬ Countable (Seg K z)) with hz | hall
  · match least K (fun z => ¬ Countable (Seg K z)) hz with
    | ⟨m, hm, hl⟩ =>
      -- every element below m is in W1, so Seg m injects into W1, hence into ℕ
      apply hm
      refine ⟨fun y => g ⟨y.val, dne K _ (fun hn => y.property.2 (hl y.val hn))⟩, fun a b e => ?_⟩
      have := hg _ _ e
      cases a with
      | mk a ha => cases b with
        | mk b hb =>
          have : a = b := congrArg Subtype.val this
          subst this
          rfl
  · have hc : ∀ z : PN, Countable (Seg K z) := fun z => dne K _ (fun hn => hall ⟨z, hn⟩)
    exact (cantor Nat).2 ⟨fun z => g ⟨z, hc z⟩, fun a b e => congrArg Subtype.val (hg _ _ e)⟩
      |> fun h => h.elim

end W1

end Found

#print axioms Found.W1.seg_countable
#print axioms Found.W1.uncountable
