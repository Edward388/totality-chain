/-
  hodge/Split24.lean — T41 cycle 815 (goal G526): for m = 3, 5, 7, 9, 11, 13 every balanced length-6 character
  (sorted, entries in (0, m)) contains a complementary pair {x, m − x} whose removal leaves a balanced length-4
  character: a 2 + 4 split (point × surface in the inductive structure; Hodge classes of Fermat surfaces are
  algebraic by Lefschetz (1,1), cited). Computation: the same holds for m = 17 and fails first at m = 6 (Triple ⊔
  Triple, a 3 + 3 split) — for odd prime degrees ≤ 17 the fourfold characters reduce to surfaces. By rfl.

  Lean 4 core plus hodge/Len6Decomp (sexts), hodge/Indecomp (bal), rfl.
-/
import hodge.Len6Decomp

namespace Split24
open Indecomp Len6Decomp

def has24 (m : Nat) (c : List Nat) : Bool :=
  c.any (fun x => let r := c.erase x; r.contains (m - x) && bal m (r.erase (m - x)))

def bad24 (m : Nat) : List (List Nat) := (sexts m).filter (fun c => bal m c && !has24 m c)

set_option maxRecDepth 200000 in
theorem s3 : bad24 3 = [] := rfl
set_option maxRecDepth 200000 in
theorem s5 : bad24 5 = [] := rfl
set_option maxRecDepth 200000 in
theorem s7 : bad24 7 = [] := rfl
set_option maxRecDepth 200000 in
theorem s9 : bad24 9 = [] := rfl
set_option maxRecDepth 200000 in
theorem s11 : bad24 11 = [] := rfl
set_option maxRecDepth 200000 in
theorem s13 : bad24 13 = [] := rfl

end Split24

#print axioms Split24.s3
#print axioms Split24.s5
#print axioms Split24.s7
#print axioms Split24.s9
#print axioms Split24.s11
#print axioms Split24.s13
