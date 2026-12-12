/-
  lib/BernDemo.lean — T46 shared library (G1879): a size test of the Bernstein checks (lib/BernSub).
  P(x) = (10x − 3)²(3 + x)^10 + 1 (degree 12, coefficients up to 10^7, minimum 1 at x = 3/10) is checked ≥ 0 on [0, 1]
  by bisection depth 10 with one `rfl` (about 3 s of kernel time on a laptop).

    demo_nn      0 ≤ P(x) on [0, 1]
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernSub

namespace LibBernDemo
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernSub

/-- the coefficients of (10x − 3)²(3 + x)^10 + 1, low degree first -/
def P : List Int := [531442, -1771470, -3247695, 4330260, 15155910, 17609724, 11787930, 5132160, 1510245, 299970, 38709, 2940, 100]

/-- **0 ≤ (10x − 3)²(3 + x)^10 + 1 on [0, 1]** (bisection depth 10). -/
theorem demo_nn {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) : O.le K.zero (pev K P x) :=
  sub_unit K O h10 P 0 10 rfl x hx hx1

end LibBernDemo

#print axioms LibBernDemo.demo_nn
