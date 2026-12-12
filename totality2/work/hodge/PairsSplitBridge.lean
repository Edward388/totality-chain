/-
  hodge/PairsSplitBridge.lean — T41 cycle 1552 (goal G526d): PairsSplit.badP m = Pairs6Split.badP m without
  evaluation (the two allPairs copies agree pointwise by induction; filters with pointwise equal predicates agree).
  With Pairs6Bridge.badP_eq this moves the three-pairs certificates Pairs6.p17 … Pairs6c.p29 to PairsSplit.badP; the
  direct definitional check in PairsSplitInst hit the recursion limit on Kamiak.

  Lean 4 core plus hodge/PairsSplit, hodge/Pairs6Split.
-/
import hodge.PairsSplit
import hodge.Pairs6Split

namespace PairsSplitBridge

theorem allPairs_eq (m : Nat) : ∀ (f : Nat) (l : List Nat), PairsSplit.allPairs m f l = Pairs6Split.allPairs m f l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | f + 1, x :: l => by
    show (l.contains (m - x) && PairsSplit.allPairs m f (l.erase (m - x)))
      = (l.contains (m - x) && Pairs6Split.allPairs m f (l.erase (m - x)))
    rw [allPairs_eq m f (l.erase (m - x))]

theorem filter_congr' {α : Type} (p q : α → Bool) (h : ∀ x, p x = q x) : ∀ (l : List α), l.filter p = l.filter q
  | [] => rfl
  | x :: l => by
    rw [Pairs6Split.filter_cons2, Pairs6Split.filter_cons2, h x, filter_congr' p q h l]

theorem badP_eq (m : Nat) : PairsSplit.badP m = Pairs6Split.badP m :=
  filter_congr' _ _ (fun c => by
    show (Indecomp.bal m c && !PairsSplit.allPairs m 7 c) = (Indecomp.bal m c && !Pairs6Split.allPairs m 7 c)
    rw [allPairs_eq]) _

end PairsSplitBridge

#print axioms PairsSplitBridge.allPairs_eq
#print axioms PairsSplitBridge.filter_congr'
#print axioms PairsSplitBridge.badP_eq
