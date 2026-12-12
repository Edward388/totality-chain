/-
  ns/Kuhn2.lean — T37 goal NS-CN1c-1 (second piece): the end facets of a Kuhn simplex. Moving the first direction
  p to the end and the base point to b + e_p keeps all vertices but the first and adds one at the end:
    verts_len      the vertex list of r has |r| + 1 points
    take_app       taking the first |l| entries of l ++ m gives l
    verts_snoc     verts c (r ++ [p]) = verts c r ++ [last vertex + e_p]
    verts_rot      (verts b (p :: r)).drop 1 = (verts (b + e_p) (r ++ [p])).take (|r| + 1)
  so the facet of (b, p :: r) opposite its first vertex is the facet of (b + e_p, r ++ [p]) opposite its last vertex
  (the door between the two simplices in the door-in/door-out pairing).
  Lean 4 core plus ns/Kuhn1. Proofs by hand.
-/
import ns.Kuhn1

namespace Kuhn2
open Kuhn1

/-- The last vertex b + Σ e_{pᵢ}. -/
def lastV (c : Nat → Int) : List Nat → (Nat → Int)
  | [] => c
  | p :: ps => lastV (padd c (unit p)) ps

theorem verts_len : ∀ (r : List Nat) (c : Nat → Int), (verts c r).length = r.length + 1
  | [], _ => rfl
  | _ :: r, c => by
    show (verts _ r).length + 1 = r.length + 1 + 1
    rw [verts_len r]

theorem take_app {α : Type} : ∀ (l m : List α) (k : Nat), k = l.length → (l ++ m).take k = l
  | [], _, k, h => by rw [h]; rfl
  | x :: l, m, k, h => by
    rw [h]
    show x :: (l ++ m).take l.length = x :: l
    rw [take_app l m l.length rfl]

theorem verts_snoc (p : Nat) : ∀ (r : List Nat) (c : Nat → Int),
    verts c (r ++ [p]) = verts c r ++ [padd (lastV c r) (unit p)]
  | [], _ => rfl
  | q :: r, c => by
    show c :: verts (padd c (unit q)) (r ++ [p]) = c :: (verts (padd c (unit q)) r ++ [padd (lastV (padd c (unit q)) r) (unit p)])
    rw [verts_snoc p r]

/-- **The end facets of neighbouring Kuhn simplices coincide.** -/
theorem verts_rot (b : Nat → Int) (p : Nat) (r : List Nat) :
    (verts b (p :: r)).drop 1 = (verts (padd b (unit p)) (r ++ [p])).take (r.length + 1) := by
  show verts (padd b (unit p)) r = _
  rw [verts_snoc p r (padd b (unit p))]
  exact (take_app _ _ _ (verts_len r _).symm).symm

end Kuhn2

#print axioms Kuhn2.lastV
#print axioms Kuhn2.verts_len
#print axioms Kuhn2.take_app
#print axioms Kuhn2.verts_snoc
#print axioms Kuhn2.verts_rot
