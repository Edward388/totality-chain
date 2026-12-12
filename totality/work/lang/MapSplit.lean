/-
  lang/MapSplit — T21: **row-chunked checking of list equalities L.map f = C.map g** (the shape of the Hecke-preservation
  certificates `pres` of the Bianchi K files), so one large `rfl` can be split into modules by rows:
    map_append   (l₁ ++ l₂).map f = l₁.map f ++ l₂.map f
    map_cat      chunk of k rows after s, plus the rows after s + k, gives the rows after s
  (list slicing facts from lang/RepSplit).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.RepSplit

namespace MapSplit

theorem map_append {α β : Type} (f : α → β) : ∀ l₁ l₂ : List α, (l₁ ++ l₂).map f = l₁.map f ++ l₂.map f
  | [], _ => rfl
  | a :: l, l₂ => congrArg (List.cons (f a)) (map_append f l l₂)

/-- **gluing a chunk of rows**. -/
theorem map_cat {α γ β : Type} (f : α → β) (g : γ → β) (L : List α) (C : List γ) (s k : Nat)
    (h₁ : ((L.drop s).take k).map f = ((C.drop s).take k).map g)
    (h₂ : (L.drop (k + s)).map f = (C.drop (k + s)).map g) :
    (L.drop s).map f = (C.drop s).map g := by
  rw [← RepSplit.take_append_drop k (L.drop s), ← RepSplit.take_append_drop k (C.drop s), map_append, map_append, h₁,
    RepSplit.drop_drop s k L, RepSplit.drop_drop s k C, h₂]

end MapSplit

#print axioms MapSplit.map_append
#print axioms MapSplit.map_cat
