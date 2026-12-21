/-
  lib/PtDerKer.lean — T46 shared library: the kernel of the derivative on R[x] in characteristic p (no zero
  divisors, 1 ≠ 0) is the subring of polynomials in x^p.
    derker_to     f' = 0 ⇒ ∃ g, f = g(x^p)
    derker_from   f = g(x^p) ⇒ f' = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtInsep

namespace LibPtDerKer
open DetChain LibRing LibPolyCRing LibPolyEv LibPtComp LibPtDer

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
theorem derker_to (hK : NoZD K) (h10 : K.one ≠ K.zero) (f : Pt K) (h : derT K f = (polyR K).zero) :
    ∃ g : Pt K, f = compT K (pw (polyR K) (Xp K) (k + 1)) g :=
  LibPtInsep.insep K k hp hc hK h10 f h

include hc in
theorem derker_from (f g : Pt K) (h : f = compT K (pw (polyR K) (Xp K) (k + 1)) g) : derT K f = (polyR K).zero := by
  rw [h]; exact LibPtFrobDer.derT_comp_pwX K k hc g

end LibPtDerKer

#print axioms LibPtDerKer.derker_to
#print axioms LibPtDerKer.derker_from
