/-
  lib/PtLucas.lean — T46 shared library: the Lucas identity in R[x] for a ring of characteristic p:
    one_add_frob    (1 + x)^p = 1 + x^p
    lucas_poly      (1 + x)^(p m + r) = (1 + x^p)^m (1 + x)^r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerRing

namespace LibPtLucas
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibPtFrob

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem one_add_frob : pw (polyR K) ((polyR K).add (polyR K).one (Xp K)) (k + 1)
    = (polyR K).add (polyR K).one (pw (polyR K) (Xp K) (k + 1)) := by
  rw [frobT_add K k hp hc, show pw (polyR K) (polyR K).one (k + 1) = (polyR K).one from LibPtFrobIter.fr_one (polyR K) k]

include hp hc in
/-- **Lucas identity:** (1 + x)^(p m + r) = (1 + x^p)^m (1 + x)^r. -/
theorem lucas_poly (m r : Nat) :
    pw (polyR K) ((polyR K).add (polyR K).one (Xp K)) ((k + 1) * m + r)
      = (polyR K).mul (pw (polyR K) ((polyR K).add (polyR K).one (pw (polyR K) (Xp K) (k + 1))) m)
          (pw (polyR K) ((polyR K).add (polyR K).one (Xp K)) r) := by
  rw [LibEuler.pw_add_r, LibEuler.pw_mul_r, one_add_frob K k hp hc]

end LibPtLucas

#print axioms LibPtLucas.one_add_frob
#print axioms LibPtLucas.lucas_poly
