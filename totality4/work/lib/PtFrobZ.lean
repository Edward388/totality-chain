/-
  lib/PtFrobZ.lean — T46 shared library: reductions of integer polynomials in characteristic p. For f ∈ ℤ[x] and its
  image f̄ = mapT castZ f in R[x], castN R p = 0 (p prime):
    fixed_mapZ        every coefficient of f̄ is fixed by a ↦ a^p
    frobZ             f̄^p = f̄(x^p)
    frobZ_iter        f̄^(p^e) = f̄(x^(p^e))
    frobZ_root        f̄(a) = 0 ⇒ f̄(a^(p^e)) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtXpXSqfree

namespace LibPtFrobZ
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtComp LibPtMap LibPtFrob LibPtFrobRoot LibInt

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

/-- The reduction of an integer polynomial. -/
def redZ (f : Pt intR) : Pt K := mapT intR K (castZ K) f

include hp hc in
theorem fixed_mapZ (f : Pt intR) (j : Nat) : fr K k (cf K (redZ K f).1 j) = cf K (redZ K f).1 j := by
  rw [show redZ K f = mapT intR K (castZ K) f from rfl, cf_mapT intR K (castZ K) (LibPtMapCheb.hZzero K)]
  exact LibFrobCastZ.castZ_frob K k hp hc _

include hp hc in
/-- **f̄^p = f̄(x^p)** for the reduction of an integer polynomial. -/
theorem frobZ (f : Pt intR) : pw (polyR K) (redZ K f) (k + 1) = compT K (pw (polyR K) (Xp K) (k + 1)) (redZ K f) :=
  frobT_fixed K k hp hc (redZ K f) (fixed_mapZ K k hp hc f)

include hp hc in
theorem frobZ_iter (f : Pt intR) (e : Nat) :
    pw (polyR K) (redZ K f) ((k + 1) ^ e) = compT K (pw (polyR K) (Xp K) ((k + 1) ^ e)) (redZ K f) :=
  LibPtFrobIter.frobT_iter K k hp hc (redZ K f) (fixed_mapZ K k hp hc f) e

include hp hc in
/-- **Conjugate roots of a reduced integer polynomial.** -/
theorem frobZ_root (f : Pt intR) (a : R) (h : evP K a (redZ K f) = K.zero) (e : Nat) :
    evP K (pw K a ((k + 1) ^ e)) (redZ K f) = K.zero :=
  frob_root_iter K k hp hc (redZ K f) (fixed_mapZ K k hp hc f) a h e

end LibPtFrobZ

#print axioms LibPtFrobZ.fixed_mapZ
#print axioms LibPtFrobZ.frobZ
#print axioms LibPtFrobZ.frobZ_iter
#print axioms LibPtFrobZ.frobZ_root
