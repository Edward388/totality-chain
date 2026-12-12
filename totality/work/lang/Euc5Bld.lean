/-
  lang/Euc5Bld — T49 (assembly tool): **from pointwise existence on a list to one function**, without choice.
  If every member π of L has some c with R π c, then one f : X → Nat has R π (f π) for all π ∈ L: induct on L and
  overwrite the value at the head using decidable equality.
    mem_tail, build
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace Euc5Bld

theorem mem_tail {X : Type} (a b : X) (L : List X) (h : b ∈ a :: L) (hne : b ≠ a) : b ∈ L :=
  match h with
  | .head _ => absurd rfl hne
  | .tail _ h' => h'

/-- **∀ π ∈ L, ∃ c, R π c ⇒ ∃ f, ∀ π ∈ L, R π (f π).** -/
theorem build {X : Type} [DecidableEq X] (R : X → Nat → Prop) :
    ∀ L : List X, (∀ π, π ∈ L → ∃ c, R π c) → ∃ f : X → Nat, ∀ π, π ∈ L → R π (f π)
  | [], _ => ⟨fun _ => 0, fun _ h => nomatch h⟩
  | a :: L, h =>
    match h a (.head _), build R L (fun π hπ => h π (.tail _ hπ)) with
    | ⟨c, hc⟩, ⟨f, hf⟩ =>
      ⟨fun x => match decEq x a with
        | isTrue _ => c
        | isFalse _ => f x,
       fun π hπ => by
        show R π (match decEq π a with
          | isTrue _ => c
          | isFalse _ => f π)
        match decEq π a with
        | isTrue e => exact (congrArg (fun t => R t c) e).mpr hc
        | isFalse ne => exact hf π (mem_tail a π L hπ ne)⟩

end Euc5Bld

#print axioms Euc5Bld.mem_tail
#print axioms Euc5Bld.build
