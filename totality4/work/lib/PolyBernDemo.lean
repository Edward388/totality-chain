/-
  lib/PolyBernDemo.lean — T46 shared library: demonstrations of generated Bernstein-tree certificates
  (work/certs/bern/gen_berntree.py: bisection with degree elevation), checked by evaluation over Q.
    lbchk_sound    p ≥ c on [l, h] from a certificate for p − c
    demo_quartic   (x^2 − 1)^2 + 1/10 ≥ 0 on [−2, 2] (4 leaves, degree 4)
    demo_quart_lb  (x^2 − 1)^2 ≥ −1/10 on [−2, 2] (same tree)
  Limit: rational arithmetic of lib/RatBase normalizes through the structural remainder LibMod.md, whose kernel
  recursion depth grows with the size of the quotients; certificates whose scaled coefficients
  b_k = C(n, k) β_k / w^n reach a few thousand (e.g. T_4 on [−1, 1], 6 leaves) exceed the recursion limit.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyBernZ

namespace LibPolyBernDemo

set_option maxRecDepth 100000

open DetChain YMChain LibORingBnd LibRing LibPolyShift LibPolyArith LibPolyBernZ
open LibRat LibRatORing LibLDLCheck LibPolyCells

/-- **Lower bounds: a certificate for p − c gives p ≥ c.** -/
theorem lbchk_sound (p : List Q) (c : Q) (t : BernTreeZ) (l h : Q) (hc : btchkZ (subL ratR p [c]) t l h = true) :
    ∀ x, ratO.le l x → ratO.le x h → ratO.le c (ev ratR p x) := fun x h0 h1 => by
  have := btchkZ_sound _ t l h hc x h0 h1
  rw [ev_subL] at this
  have e : ev ratR [c] x = c := by show ratR.add c (ratR.mul x ratR.zero) = c; lib_ring
  rw [e] at this
  exact le_of_sub_nn ratR ratO this

/-- **(x^2 − 1)^2 + 1/10 ≥ 0 on [−2, 2].** -/
theorem demo_quartic : ∀ x, ratO.le (mkQ (-2) 0) x → ratO.le x (mkQ 2 0) →
    ratO.le ratR.zero (ev ratR [mkQ 11 9, ratR.zero, mkQ (-2) 0, ratR.zero, ratR.one] x) :=
  btchkZ_sound _
    (BernTreeZ.node (mkQ (0) 0) (BernTreeZ.node (mkQ (-1) 0) (BernTreeZ.leaf 4 [(mkQ (91) 9), (mkQ (62) 4), (mkQ (23) 4), (mkQ (2) 4), (mkQ (1) 9)]) (BernTreeZ.leaf 4 [(mkQ (1) 9), (mkQ (2) 4), (mkQ (23) 4), (mkQ (22) 4), (mkQ (11) 9)])) (BernTreeZ.node (mkQ (1) 0) (BernTreeZ.leaf 4 [(mkQ (11) 9), (mkQ (22) 4), (mkQ (23) 4), (mkQ (2) 4), (mkQ (1) 9)]) (BernTreeZ.leaf 4 [(mkQ (1) 9), (mkQ (2) 4), (mkQ (23) 4), (mkQ (62) 4), (mkQ (91) 9)]))) _ _ rfl

/-- (x^2 − 1)^2 as a coefficient list. -/
def quart : List Q := [ratR.one, ratR.zero, mkQ (-2) 0, ratR.zero, ratR.one]

/-- **(x^2 − 1)^2 ≥ −1/10 on [−2, 2]** (the same generated tree, through lbchk_sound). -/
theorem demo_quart_lb : ∀ x, ratO.le (mkQ (-2) 0) x → ratO.le x (mkQ 2 0) → ratO.le (mkQ (-1) 9) (ev ratR quart x) :=
  lbchk_sound quart (mkQ (-1) 9)
    (BernTreeZ.node (mkQ (0) 0) (BernTreeZ.node (mkQ (-1) 0) (BernTreeZ.leaf 4 [(mkQ (91) 9), (mkQ (62) 4), (mkQ (23) 4), (mkQ (2) 4), (mkQ (1) 9)]) (BernTreeZ.leaf 4 [(mkQ (1) 9), (mkQ (2) 4), (mkQ (23) 4), (mkQ (22) 4), (mkQ (11) 9)])) (BernTreeZ.node (mkQ (1) 0) (BernTreeZ.leaf 4 [(mkQ (11) 9), (mkQ (22) 4), (mkQ (23) 4), (mkQ (2) 4), (mkQ (1) 9)]) (BernTreeZ.leaf 4 [(mkQ (1) 9), (mkQ (2) 4), (mkQ (23) 4), (mkQ (62) 4), (mkQ (91) 9)]))) _ _ rfl

end LibPolyBernDemo

#print axioms LibPolyBernDemo.lbchk_sound
#print axioms LibPolyBernDemo.demo_quartic
#print axioms LibPolyBernDemo.demo_quart_lb
