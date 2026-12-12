/-
  lib/PtTU.lean — T46 shared library: mixed products of Chebyshev polynomials of the two kinds, as
  equalities in the polynomial ring Pt K of lib/PolyCRing:
    tu_double_T          2 T_(n+1) U_n = U_(2n+1)
    mix_T                2 T_a U_(a+d) = U_(2a+d) + U_d
    two_T_T              2 T_(k+2) = U_(k+2) − U_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtCG
import lib.ChebTU
import lib.ChebMix

namespace LibPtTU
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPtCheb LibPolyCRingDemo

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- **2 T_(n+1) U_n = U_(2n+1).** -/
theorem tu_double_T (n : Nat) : (polyR K).mul (twoT K) ((polyR K).mul (Tt K (n + 1)) (Ut K n)) = Ut K (2 * n + 1) := by
  have h := emb_ext K _ _ (LibChebTU.tu_double K n)
  rw [emb_mulC, emb_mul, emb_two] at h
  exact h

/-- **2 T_a U_(a+d) = U_(2a+d) + U_d.** -/
theorem mix_T (a d : Nat) :
    (polyR K).mul (twoT K) ((polyR K).mul (Tt K a) (Ut K (a + d))) = (polyR K).add (Ut K (a + a + d)) (Ut K d) := by
  have h := emb_ext K _ _ (LibChebMix.mix_formula K a d)
  rw [emb_mulC, emb_mul, emb_add, emb_two] at h
  exact h

/-- **2 T_(k+2) = U_(k+2) − U_k.** -/
theorem two_T_T (k : Nat) :
    (polyR K).mul (twoT K) (Tt K (k + 2)) = (polyR K).add (Ut K (k + 2)) ((polyR K).neg (Ut K k)) := by
  have h := emb_ext K _ _ (LibChebTU.two_T K k)
  rw [emb_mulC, emb_add, emb_neg, emb_two] at h
  exact h

end LibPtTU

#print axioms LibPtTU.tu_double_T
#print axioms LibPtTU.mix_T
#print axioms LibPtTU.two_T_T
