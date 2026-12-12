/-
  hodge/Pairs6Split.lean — T41 cycle 953 (goal G560): splitting the length-6 pair check by the first entry.
  sexts m = ext m (quints m) is the concatenation over the first entry x of x :: l (l ∈ quints m, head l ≥ x), so
    badP_split   badP m = flatten [badAt m x | 1 ≤ x < m]
  and badP m = [] follows from the pieces badAt m x = [], each a smaller rfl (the single rfl for p = 23 exceeded
  the recursion limit on Kamiak). Own filter lemmas (core List.filter_append, filter_cons use propext).

  Lean 4 core plus hodge/Len6Decomp (quints, sexts, ext), hodge/Indecomp (bal).
-/
import hodge.Len6Decomp

namespace Pairs6Split
open Indecomp Len6Decomp

/-- copies of Pairs6.allPairs / Pairs6.badP (Pairs6 itself is a Kamiak-only build); definitionally equal -/
def allPairs (m : Nat) : Nat → List Nat → Bool
  | 0, _ => false
  | _, [] => true
  | f + 1, x :: l => l.contains (m - x) && allPairs m f (l.erase (m - x))

def badP (m : Nat) : List (List Nat) := (sexts m).filter (fun c => bal m c && !allPairs m 7 c)

def headGe (x : Nat) (l : List Nat) : Bool := match l with
  | y :: _ => Nat.ble x y
  | [] => false

def badAt (m x : Nat) : List (List Nat) :=
  (((quints m).filter (headGe x)).map (fun l => x :: l)).filter (fun c => bal m c && !allPairs m 7 c)

theorem filter_cons2 {α : Type} (p : α → Bool) (x : α) (l : List α) :
    List.filter p (x :: l) = cond (p x) (x :: List.filter p l) (List.filter p l) := by
  show (match p x with | true => x :: List.filter p l | false => List.filter p l) = _
  cases p x <;> rfl

theorem filter_app {α : Type} (p : α → Bool) : ∀ (a b : List α), (a ++ b).filter p = a.filter p ++ b.filter p
  | [], _ => rfl
  | x :: a, b => by
    show List.filter p (x :: (a ++ b)) = List.filter p (x :: a) ++ List.filter p b
    rw [filter_cons2, filter_cons2, filter_app p a b]
    cases p x <;> rfl

theorem filter_flat_map {α β : Type} (p : α → Bool) (g : β → List α) :
    ∀ (L : List β), ((L.map g).flatten).filter p = (L.map (fun x => (g x).filter p)).flatten
  | [] => rfl
  | x :: L => by
    show (g x ++ (L.map g).flatten).filter p = (g x).filter p ++ (L.map (fun x => (g x).filter p)).flatten
    rw [filter_app, filter_flat_map p g L]

theorem badP_split (m : Nat) :
    badP m = (((List.range m).filter (fun x => Nat.ble 1 x)).map (badAt m)).flatten :=
  filter_flat_map _ _ _

theorem p7 : badP 7 = [] := by
  rw [badP_split]
  show badAt 7 1 ++ (badAt 7 2 ++ (badAt 7 3 ++ (badAt 7 4 ++ (badAt 7 5 ++ (badAt 7 6 ++ []))))) = []
  rfl

end Pairs6Split

#print axioms Pairs6Split.filter_app
#print axioms Pairs6Split.badP_split
#print axioms Pairs6Split.p7
