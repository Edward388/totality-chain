/-
  hodge/Pairs6Bridge.lean — T41 goal G560/G697 (Kamiak): Pairs6.badP m = Pairs6Split.badP m without evaluation — the
  two allPairs functions agree pointwise (same equations, induction), and filters with pointwise equal predicates
  agree. Used by Pairs6b / Pairs6c to move from the piece-wise checks to Pairs6.badP.

  Lean 4 core plus hodge/Pairs6 (badP, allPairs), hodge/Pairs6Split.
-/
import hodge.Pairs6
import hodge.Pairs6Split

namespace Pairs6Bridge

theorem allPairs_eq (m : Nat) : ∀ (f : Nat) (l : List Nat), Pairs6.allPairs m f l = Pairs6Split.allPairs m f l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | f + 1, x :: l => by
    show (l.contains (m - x) && Pairs6.allPairs m f (l.erase (m - x)))
      = (l.contains (m - x) && Pairs6Split.allPairs m f (l.erase (m - x)))
    rw [allPairs_eq m f (l.erase (m - x))]

theorem filter_congr' {α : Type} (p q : α → Bool) (h : ∀ x, p x = q x) : ∀ (l : List α), l.filter p = l.filter q
  | [] => rfl
  | x :: l => by
    rw [Pairs6Split.filter_cons2, Pairs6Split.filter_cons2, h x, filter_congr' p q h l]

theorem badP_eq (m : Nat) : Pairs6.badP m = Pairs6Split.badP m :=
  filter_congr' _ _ (fun c => by
    show (Indecomp.bal m c && !Pairs6.allPairs m 7 c) = (Indecomp.bal m c && !Pairs6Split.allPairs m 7 c)
    rw [allPairs_eq]) _

end Pairs6Bridge

#print axioms Pairs6Bridge.allPairs_eq
#print axioms Pairs6Bridge.filter_congr'
#print axioms Pairs6Bridge.badP_eq
