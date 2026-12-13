/-
  bsd/LawTup6/T.lean — BSD goal T39F-E1c-1d: the definitions of bsd/LawTup6 (the tuple tupX3, tupY3, tupZ3 and the
  valuation aρ), split from the one-file draft by tools/law_tup_mf.py so the three evaluation proofs
  (bsd/LawTup6/EX, EY, EZ) are checked in parallel. Lean 4 core plus bsd/KIExpr.
-/
import bsd.KIExpr

namespace LawTup6
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

/-- The curve coefficients a1, a2, a3, a4, a6 as a valuation. -/
def aρ (E : WCurve) : Nat → Int
  | 0 => E.a1
  | 1 => E.a2
  | 2 => E.a3
  | 3 => E.a4
  | _ + 4 => E.a6

/-- The X3 entry of the tuple. -/
def tupX3 (E : WCurve) : IPoly := [(evI (aρ E) (.mul (.c (3)) (.v 4)), [0,0,2,1,0,1]), (evI (aρ E) (.mul (.c (-1)) (.v 2)), [0,0,2,1,1,0]), (evI (aρ E) (.mul (.c (1)) (.v 3)), [0,0,2,2,0,0]), (evI (aρ E) (.mul (.c (-2)) (.v 2)), [0,1,1,1,0,1]), (evI (aρ E) (.c (-2)), [0,1,1,1,1,0]), (evI (aρ E) (.mul (.c (-1)) (.v 0)), [0,1,1,2,0,0]), (evI (aρ E) (.c (-1)), [0,2,0,1,0,1]), (evI (aρ E) (.mul (.c (-3)) (.v 4)), [1,0,1,0,0,2]), (evI (aρ E) (.mul (.c (2)) (.v 2)), [1,0,1,0,1,1]), (evI (aρ E) (.c (1)), [1,0,1,0,2,0]), (evI (aρ E) (.mul (.c (1)) (.v 1)), [1,0,1,2,0,0]), (evI (aρ E) (.mul (.c (1)) (.v 2)), [1,1,0,0,0,2]), (evI (aρ E) (.c (2)), [1,1,0,0,1,1]), (evI (aρ E) (.mul (.c (-1)) (.v 3)), [2,0,0,0,0,2]), (evI (aρ E) (.mul (.c (1)) (.v 0)), [2,0,0,0,1,1]), (evI (aρ E) (.mul (.c (-1)) (.v 1)), [2,0,0,1,0,1])]

/-- The Y3 entry of the tuple. -/
def tupY3 (E : WCurve) : IPoly := [(evI (aρ E) (.add (.mul (.mul (.c (-1)) (.v 2)) (.v 2)) (.mul (.c (-3)) (.v 4))), [0,0,2,0,1,1]), (evI (aρ E) (.add (.mul (.mul (.c (-3)) (.v 0)) (.v 4)) (.mul (.mul (.c (1)) (.v 2)) (.v 3))), [0,0,2,1,0,1]), (evI (aρ E) (.mul (.c (-1)) (.v 3)), [0,0,2,1,1,0]), (evI (aρ E) (.add (.mul (.mul (.c (-1)) (.v 0)) (.v 3)) (.mul (.mul (.c (1)) (.v 1)) (.v 2))), [0,0,2,2,0,0]), (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 2)) (.v 2)) (.mul (.c (3)) (.v 4))), [0,1,1,0,0,2]), (evI (aρ E) (.c (1)), [0,1,1,0,2,0]), (evI (aρ E) (.add (.mul (.mul (.c (2)) (.v 0)) (.v 2)) (.mul (.c (2)) (.v 3))), [0,1,1,1,0,1]), (evI (aρ E) (.mul (.c (2)) (.v 0)), [0,1,1,1,1,0]), (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 0)) (.mul (.c (1)) (.v 1))), [0,1,1,2,0,0]), (evI (aρ E) (.c (-1)), [0,2,0,0,1,1]), (evI (aρ E) (.add (.mul (.mul (.c (3)) (.v 0)) (.v 4)) (.mul (.mul (.c (-1)) (.v 2)) (.v 3))), [1,0,1,0,0,2]), (evI (aρ E) (.add (.mul (.mul (.c (-2)) (.v 0)) (.v 2)) (.mul (.c (-2)) (.v 3))), [1,0,1,0,1,1]), (evI (aρ E) (.mul (.c (-2)) (.v 1)), [1,0,1,1,1,0]), (evI (aρ E) (.add (.mul (.mul (.c (-1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))), [1,0,1,2,0,0]), (evI (aρ E) (.mul (.c (1)) (.v 3)), [1,1,0,0,0,2]), (evI (aρ E) (.mul (.c (-2)) (.v 0)), [1,1,0,0,1,1]), (evI (aρ E) (.mul (.c (2)) (.v 1)), [1,1,0,1,0,1]), (evI (aρ E) (.c (3)), [1,1,0,2,0,0]), (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 3)) (.mul (.mul (.c (-1)) (.v 1)) (.v 2))), [2,0,0,0,0,2]), (evI (aρ E) (.add (.mul (.mul (.c (-1)) (.v 0)) (.v 0)) (.mul (.c (-1)) (.v 1))), [2,0,0,0,1,1]), (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (-3)) (.v 2))), [2,0,0,1,0,1]), (evI (aρ E) (.c (-3)), [2,0,0,1,1,0])]

/-- The Z3 entry of the tuple. -/
def tupZ3 (E : WCurve) : IPoly := [(evI (aρ E) (.mul (.c (1)) (.v 2)), [0,0,2,0,1,1]), (evI (aρ E) (.c (1)), [0,0,2,0,2,0]), (evI (aρ E) (.mul (.c (-1)) (.v 3)), [0,0,2,1,0,1]), (evI (aρ E) (.mul (.c (1)) (.v 0)), [0,0,2,1,1,0]), (evI (aρ E) (.mul (.c (-1)) (.v 1)), [0,0,2,2,0,0]), (evI (aρ E) (.mul (.c (-1)) (.v 2)), [0,1,1,0,0,2]), (evI (aρ E) (.c (-1)), [0,2,0,0,0,2]), (evI (aρ E) (.mul (.c (1)) (.v 3)), [1,0,1,0,0,2]), (evI (aρ E) (.c (-3)), [1,0,1,2,0,0]), (evI (aρ E) (.mul (.c (-1)) (.v 0)), [1,1,0,0,0,2]), (evI (aρ E) (.mul (.c (1)) (.v 1)), [2,0,0,0,0,2]), (evI (aρ E) (.c (3)), [2,0,0,1,0,1])]

end LawTup6

#print axioms LawTup6.aρ
#print axioms LawTup6.tupX3
#print axioms LawTup6.tupY3
#print axioms LawTup6.tupZ3
