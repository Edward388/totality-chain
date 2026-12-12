/-
  ns/Kuhn15.lean — T37 goal NS-CN1c-3 (the top face): a Kuhn simplex of {0, …, M}^{m+1} whose first direction is the
  last coordinate m and whose base has last coordinate c has, after removing vertex 0, the facet
  {v ++ [c + 1] : v a vertex of the m-dimensional Kuhn simplex (b', r)}. So its facet labels under ℓ are the labels
  of (b', r) under the face labelling ℓ'(v) = ℓ(v ++ [c + 1]).
    inc_snoc, inc_last     incAt on b ++ [c]
    vl_snoc                vertices of (b ++ [c], r) for directions r below |b|
    vl_top                 vertices of (b ++ [c], |b| :: r)
    labs_top               the facet labels: eraseN (labels of (b ++ [c], |b| :: r)) 0 = labels of (b, r) under ℓ'
  Lean 4 core plus ns/Kuhn9, ns/Kuhn7. Proofs by hand.
-/
import ns.Kuhn7
import ns.Kuhn9

namespace Kuhn15
open Kuhn3 Kuhn5 Kuhn6 Kuhn7 Kuhn8 Kuhn9

theorem inc_snoc (c : Nat) : ∀ (b : List Nat) (p : Nat), p < b.length → incAt (b ++ [c]) p = incAt b p ++ [c]
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, p + 1, h => by
    show x :: incAt (xs ++ [c]) p = x :: (incAt xs p ++ [c])
    rw [inc_snoc c xs p (Nat.le_of_succ_le_succ h)]

theorem inc_last (c : Nat) : ∀ b : List Nat, incAt (b ++ [c]) b.length = b ++ [c + 1]
  | [] => rfl
  | x :: xs => by
    show x :: incAt (xs ++ [c]) xs.length = x :: (xs ++ [c + 1])
    rw [inc_last c xs]

/-- **Vertices of (b ++ [c], r).** -/
theorem vl_snoc (c : Nat) : ∀ (r b : List Nat), AllLt b.length r → vl (b ++ [c]) r = (vl b r).map (fun v => v ++ [c])
  | [], _, _ => rfl
  | p :: r, b, h => by
    show (b ++ [c]) :: vl (incAt (b ++ [c]) p) r = (b ++ [c]) :: (vl (incAt b p) r).map (fun v => v ++ [c])
    have h2 : AllLt (incAt b p).length r := by
      rw [len_inc]
      exact h.2
    rw [inc_snoc c b p h.1, vl_snoc c r (incAt b p) h2]

/-- **Vertices of (b ++ [c], |b| :: r).** -/
theorem vl_top (c : Nat) (b r : List Nat) (hr : AllLt b.length r) :
    vl (b ++ [c]) (b.length :: r) = (b ++ [c]) :: (vl b r).map (fun v => v ++ [c + 1]) := by
  show (b ++ [c]) :: vl (incAt (b ++ [c]) b.length) r = _
  rw [inc_last c b, vl_snoc (c + 1) r b hr]

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : ∀ L : List α, (L.map f).map g = L.map (fun x => g (f x))
  | [] => rfl
  | x :: L => by
    show g (f x) :: (L.map f).map g = g (f x) :: L.map (fun x => g (f x))
    rw [map_map' f g L]

/-- **The facet labels on the top face.** -/
theorem labs_top (ℓ : List Nat → Nat) (c : Nat) (b r : List Nat) (hr : AllLt b.length r) (j : Nat) :
    eraseN (labsOf ℓ (b ++ [c], b.length :: r, 0)) 0 = labsOf (fun v => ℓ (v ++ [c + 1])) (b, r, j) := by
  show eraseN ((vl (b ++ [c]) (b.length :: r)).map ℓ) 0 = (vl b r).map (fun v => ℓ (v ++ [c + 1]))
  rw [erase_map, vl_top c b r hr]
  exact map_map' (fun v => v ++ [c + 1]) ℓ (vl b r)

end Kuhn15

#print axioms Kuhn15.inc_snoc
#print axioms Kuhn15.inc_last
#print axioms Kuhn15.vl_snoc
#print axioms Kuhn15.vl_top
#print axioms Kuhn15.map_map'
#print axioms Kuhn15.labs_top
