/-
  ns/Kuhn1.lean — T37 goal NS-CN1c-1 (approximate zeros by a Sperner argument, first piece): the vertices of a Kuhn
  simplex of the integer grid. Points are functions ℕ → ℤ compared pointwise (no function extensionality).
  For a base point b and a list of directions p₀, p₁, … the vertices are b, b + e_{p₀}, b + e_{p₀} + e_{p₁}, …
    unit, padd, PEq, verts       unit vectors, pointwise sum and equality, the vertex list
    peq_refl, peq_symm, peq_trans, padd_congr, padd_comm4
    verts_congr                  pointwise-equal bases give pointwise-equal vertex lists (LEq)
    verts_swap                   swapping two neighbouring directions p, q changes exactly one vertex:
                                 verts b (p :: q :: r) and verts b (q :: p :: r) agree at the base and from the
                                 third vertex on
  These are the facet-neighbour relations of the Kuhn triangulation used by the door-in/door-out pairing.
  Lean 4 core plus lib/IntRing. Proofs by hand.
-/
import lib.IntRing

namespace Kuhn1
open LibInt

/-- The unit vector e_k. -/
def unit (k : Nat) (j : Nat) : Int :=
  match Nat.beq j k with
  | true => 1
  | false => 0

def padd (x y : Nat → Int) : Nat → Int := fun j => x j + y j

/-- Pointwise equality. -/
def PEq (x y : Nat → Int) : Prop := ∀ j, x j = y j

theorem peq_refl (x : Nat → Int) : PEq x x := fun _ => rfl

theorem peq_symm {x y : Nat → Int} (h : PEq x y) : PEq y x := fun j => (h j).symm

theorem peq_trans {x y z : Nat → Int} (h1 : PEq x y) (h2 : PEq y z) : PEq x z := fun j => (h1 j).trans (h2 j)

theorem padd_congr {x x' : Nat → Int} (y : Nat → Int) (h : PEq x x') : PEq (padd x y) (padd x' y) := fun j => by
  show x j + y j = x' j + y j
  rw [h j]

theorem add_comm4 (a b c : Int) : a + b + c = a + c + b := by
  lib_int

theorem padd_comm4 (x : Nat → Int) (p q : Nat) :
    PEq (padd (padd x (unit p)) (unit q)) (padd (padd x (unit q)) (unit p)) := fun j =>
  add_comm4 (x j) (unit p j) (unit q j)

/-- The vertices b, b + e_{p₀}, b + e_{p₀} + e_{p₁}, … -/
def verts (b : Nat → Int) : List Nat → List (Nat → Int)
  | [] => [b]
  | p :: ps => b :: verts (padd b (unit p)) ps

/-- Pointwise equality of lists of points. -/
def LEq : List (Nat → Int) → List (Nat → Int) → Prop
  | [], [] => True
  | x :: xs, y :: ys => PEq x y ∧ LEq xs ys
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem verts_congr : ∀ (ps : List Nat) (b b' : Nat → Int), PEq b b' → LEq (verts b ps) (verts b' ps)
  | [], _, _, h => ⟨h, trivial⟩
  | p :: ps, _, _, h => ⟨h, verts_congr ps _ _ (padd_congr (unit p) h)⟩

/-- **Swapping two neighbouring directions changes exactly the middle vertex.** -/
theorem verts_swap (b : Nat → Int) (p q : Nat) (r : List Nat) :
    (verts b (p :: q :: r)).head? = (verts b (q :: p :: r)).head? ∧
    LEq ((verts b (p :: q :: r)).drop 2) ((verts b (q :: p :: r)).drop 2) := by
  refine ⟨rfl, ?_⟩
  show LEq (verts (padd (padd b (unit p)) (unit q)) r) (verts (padd (padd b (unit q)) (unit p)) r)
  exact verts_congr r _ _ (padd_comm4 b p q)

end Kuhn1

#print axioms Kuhn1.unit
#print axioms Kuhn1.peq_refl
#print axioms Kuhn1.peq_symm
#print axioms Kuhn1.peq_trans
#print axioms Kuhn1.padd_congr
#print axioms Kuhn1.add_comm4
#print axioms Kuhn1.padd_comm4
#print axioms Kuhn1.verts
#print axioms Kuhn1.verts_congr
#print axioms Kuhn1.verts_swap
