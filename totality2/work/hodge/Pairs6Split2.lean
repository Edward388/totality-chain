/-
  hodge/Pairs6Split2.lean — T41 goal G785 (splitting the length-6 pair check once more): quints m is the
  concatenation over its first entry y of y :: l (l in quads m, head l >= y), so the piece badAt m x of
  hodge/Pairs6Split is the concatenation over y of the smaller pieces
      badAt2 m x y = [x :: y :: l | l in quads m, head l >= y, y >= x, bal, not allPairs].
  The pieces badAt 37 x for x <= 6 exceeded the recursion limit on Kamiak as single rfl; their y-pieces are smaller.
    badAt2           the smaller piece
    map_app, map_flat   map over an append and a concatenation
    badAt_split2     badAt m x = flatten [badAt2 m x y | 1 <= y < m]
  Lean 4 core plus hodge/Pairs6Split. Proofs by hand.
-/
import hodge.Pairs6Split

namespace Pairs6Split2
open Indecomp Len4Class Len6Decomp Pairs6Split

/-- The first entries y of quints m, after x. -/
def qy (m y : Nat) : List (List Nat) := ((quads m).filter (headGe y)).map (fun l => y :: l)

/-- The smaller piece: first entry x, second entry y. -/
def badAt2 (m x y : Nat) : List (List Nat) :=
  (((qy m y).filter (headGe x)).map (fun l => x :: l)).filter (fun c => bal m c && !allPairs m 7 c)

/-- **map over an append.** -/
theorem map_app {α γ : Type} (f : α → γ) : ∀ (a b : List α), (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | y :: a, b => by
    show f y :: (a ++ b).map f = f y :: (a.map f ++ b.map f)
    rw [map_app f a b]

/-- **map over a concatenation.** -/
theorem map_flat {α β γ : Type} (f : α → γ) (g : β → List α) :
    ∀ (L : List β), ((L.map g).flatten).map f = (L.map (fun x => (g x).map f)).flatten
  | [] => rfl
  | x :: L => by
    show (g x ++ (L.map g).flatten).map f = (g x).map f ++ (L.map (fun x => (g x).map f)).flatten
    rw [map_app f (g x) ((L.map g).flatten), map_flat f g L]

/-- **quints m as a concatenation over the first entry.** -/
theorem quints_flat (m : Nat) : quints m = (((List.range m).filter (fun x => Nat.ble 1 x)).map (qy m)).flatten :=
  rfl

/-- **badAt m x = flatten [badAt2 m x y | 1 <= y < m].** -/
theorem badAt_split2 (m x : Nat) :
    badAt m x = (((List.range m).filter (fun y => Nat.ble 1 y)).map (badAt2 m x)).flatten := by
  show ((((quints m).filter (headGe x)).map (fun l => x :: l)).filter (fun c => bal m c && !allPairs m 7 c)) = _
  rw [quints_flat, filter_flat_map, map_flat, filter_flat_map]
  all_goals rfl

end Pairs6Split2

#print axioms Pairs6Split2.qy
#print axioms Pairs6Split2.badAt2
#print axioms Pairs6Split2.map_app
#print axioms Pairs6Split2.map_flat
#print axioms Pairs6Split2.quints_flat
#print axioms Pairs6Split2.badAt_split2
