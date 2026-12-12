/-
  bsd/Rank42486.lean — T39 (goal G289): the 2-descent of the congruent curve E : y² = x³ − n²x, n = 42486.
    row_ok        the three points G1, G2, G3 of Rank3Cert12 lie on E and their descent images with those of E[2]
                  span 32 = 2³·2² classes (lower side: rank E(Q) ≥ 3)
    card_V        the class set V (bsd/VSet) has exactly 32 elements
    image_in_V    every rational point of E outside E[2] has its descent class in V (bsd/Assemble3; upper side:
                  the descent image of E(Q) is V, so E(Q)/2E(Q) has order 32 and rank E(Q) = 3 once the descent
                  map E(Q)/2E(Q) → classes is known to be an injective homomorphism)
  Lean 4 core plus bsd/Rank3Cert12, bsd/Assemble3.
-/
import bsd.Rank3Cert12
import bsd.Assemble3

namespace Rank42486
open Rank3Cert2

def row : Nat × Pt × Pt × Pt :=
  (42486, (true, 46818, 1, 4255848), (true, 63948, 1, 12086172), (false, 5475, 1, 3117465))

theorem row_mem : row ∈ Rank3Cert12.rows := by
  unfold Rank3Cert12.rows
  repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

set_option maxRecDepth 100000 in
theorem row_ok : onRow row = true ∧ indepRow3 row = true := ⟨rfl, rfl⟩

def b2n (b : Bool) : Nat := match b with
  | true => 1
  | false => 0

/-- f true + f false -/
def sumB (f : Bool → Nat) : Nat := f true + f false

/-- number of classes (β₁, β₂) with inV β₁ β₂ = true -/
def cntV : Nat :=
  sumB fun s1 => sumB fun a1 => sumB fun b1 => sumB fun c1 => sumB fun d1 =>
  sumB fun s2 => sumB fun a2 => sumB fun b2 => sumB fun c2 => sumB fun d2 =>
    b2n (VSet.inV s1 a1 b1 c1 d1 s2 a2 b2 c2 d2)

theorem card_V : cntV = 32 := rfl

/-- **Descent image of E_42486(Q) \ E[2] ⊆ V, |V| = 32, and V is reached by three independent points.** -/
theorem image_in_V (x y : LibRat.Q) (o : QModel.OnE x y) (nd : TransStep.ND x) :
    ∃ β1 β2 : B5S.B5, TransStep.HC x β1 β2 ∧ TransStep2.inVB β1 β2 = true :=
  Assemble3.image_in_V x y o nd

end Rank42486

#print axioms Rank42486.row_mem
#print axioms Rank42486.row_ok
#print axioms Rank42486.card_V
#print axioms Rank42486.image_in_V
