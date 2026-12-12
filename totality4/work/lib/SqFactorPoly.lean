/-
  lib/SqFactorPoly.lean — T46 shared library (G1964): square factors. If P ≡ S²·R (checked by identG) and R ≥ 0 then P ≥ 0;
  this handles zeros where P touches 0 (double roots), which Bernstein and Pólya certificates cannot reach.
  Used by work/gen_cert.py --sqfree / --square.

    sq_factor     identG P (S² · R), 0 ≤ R ⇒ 0 ≤ P
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNFast2
import lib.PolyaSubst

namespace LibSqFactorPoly
open DetChain LibRing YMChain LibPolyN LibPolyNFast2

theorem sq_factor {R : Type} (K : CRing R) (O : ORing K) (P S Rm : PEN) (h : identG P (.mul (.pow S 2) Rm) = true)
    (env : List R) (hR : O.le K.zero (evalEN K env Rm)) : O.le K.zero (evalEN K env P) := by
  rw [identG_sound K _ _ h env]
  show O.le K.zero (K.mul (pw K (evalEN K env S) 2) (evalEN K env Rm))
  have hs : pw K (evalEN K env S) 2 = K.mul (evalEN K env S) (evalEN K env S) := by
    show K.mul (K.mul K.one _) _ = _; generalize evalEN K env S = s; lib_ring
  rw [hs]
  exact O.mul_nonneg _ _ (LibPolyaSubst.sq_nn K O _) hR

end LibSqFactorPoly

#print axioms LibSqFactorPoly.sq_factor
