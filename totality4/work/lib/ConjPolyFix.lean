/-
  lib/ConjPolyFix.lean — T46 shared library: for c^(p^e) = c the conjugate polynomial Π_(j<e) (x − c^(p^j)) is
  fixed by the Frobenius on coefficients, so its coefficients lie in the prime field (characteristic p):
    mapT_fr_conjP    mapT (·^p) P_c = P_c
    cf_conjP_fixed   every coefficient a of P_c has a^p = a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjPoly

namespace LibConjPolyFix
open DetChain LibRing LibPolyCRing LibPtRoots LibPtFrob LibConjList LibConjPoly

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **The Frobenius fixes the conjugate polynomial.** -/
theorem mapT_fr_conjP (c : R) : ∀ e, pw K c ((k + 1) ^ e) = c →
    LibPtMap.mapT K K (fr K k) (conjP K k c e) = conjP K k c e
  | 0, _ => LibPtMap.mapT_one K K (fr K k) (fr_zero K k) (LibPtFrobIter.fr_one K k)
  | e + 1, h => by
    show LibPtMap.mapT K K (fr K k) (prodLin K (conjL K k c (e + 1))) = prodLin K (c :: conjL K k (fr K k c) e)
    rw [LibPtMapMonic.mapT_prodLin K K (fr K k) (LibPtFrobIter.fr_add K k hp hc) (LibPtFrobIter.fr_mul K k)
        (LibPtFrobIter.fr_neg K k hp hc) (fr_zero K k) (LibPtFrobIter.fr_one K k),
      map_fr_conjL, conjL_rot K k c e h, LibPtProdRot.prodLin_rot]

include hp hc in
/-- **Coefficients of the conjugate polynomial are fixed by the Frobenius.** -/
theorem cf_conjP_fixed (c : R) (e : Nat) (h : pw K c ((k + 1) ^ e) = c) (j : Nat) :
    pw K (LibSylvRes.cf K (conjP K k c e).1 j) (k + 1) = LibSylvRes.cf K (conjP K k c e).1 j := by
  have h1 := LibPtMap.cf_mapT K K (fr K k) (fr_zero K k) (conjP K k c e) j
  rw [mapT_fr_conjP K k hp hc c e h] at h1
  exact h1.symm

end LibConjPolyFix

#print axioms LibConjPolyFix.mapT_fr_conjP
#print axioms LibConjPolyFix.cf_conjP_fixed
