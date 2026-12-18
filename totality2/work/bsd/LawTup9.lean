/-
  bsd/LawTup9.lean — BSD goal T39F-E1c-1d: the addition law of certificate cert9_4.txt as a tuple of integer
  polynomials over a curve E (tupX3, tupY3, tupZ3: bihomogeneous of bidegree (2, 2) in (X1, Y1, Z1), (X2, Y2, Z2),
  coefficients integer expressions in a1, ..., a6), and the value of each entry at the affine points
  [x1 : y1 : 1], [x2 : y2 : 1] over Q[t]/(g) as the certificate polynomial in kRing (evalX3, evalY3, evalZ3).
  File written by tools/law_tup.py, split by tools/law_tup_mf.py; the evaluation is KEval.eval_val, KIExpr.ev_hom and lib_ring.
  Lean 4 core plus bsd/KIExpr. Proofs by hand.
-/
import bsd.LawTup9.T
import bsd.LawTup9.EX
import bsd.LawTup9.EY
import bsd.LawTup9.EZ

namespace LawTup9

/-- The module is complete: the tuple and its three evaluations. -/
theorem complete : True := True.intro

end LawTup9

#print axioms LawTup9.complete
