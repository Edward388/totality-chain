/-
  lib/ResThreeWay.lean — T46 shared library: three computations of the same Int resultant agree, by rfl —
  the Sylvester determinant, the Euclid-style evaluator of lib/ResEuInt, and the norm det g(C_f) at the row
  companion matrix (lib/NormResGen: det g(C_f) = ((−1)^(n+m'))^n Res_n(f, g)).
    demo_tw1   f = x³ − x − 1, g = x² + 3x + 5
    demo_tw2   f = x² + 1, g = x³ − 2x + 7
  Lean 4 core only, no axioms.
-/
import lib.ResEuInt
import lib.NormResGen

namespace LibResThreeWay
open DetChain LibDet LibSylvRes LibDetCompanion LibDetEigOps LibResEuInt

theorem demo_tw1a : LibResEuInt.resEu 10 [-1, -1, 0, 1] [5, 3, 1]
    = det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [-1, -1, 0, 1] [5, 3, 1]) := by rfl

theorem demo_tw1b : det LibInt.intR 3 (evM LibInt.intR 3 (comp LibInt.intR 3 (cf LibInt.intR [-1, -1, 0, 1])) [5, 3, 1])
    = det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [-1, -1, 0, 1] [5, 3, 1]) := by rfl

theorem demo_tw2a : LibResEuInt.resEu 10 [1, 0, 1] [7, -2, 0, 1]
    = det LibInt.intR (3 + 2) (sylv LibInt.intR 3 [1, 0, 1] [7, -2, 0, 1]) := by rfl

theorem demo_tw2b : det LibInt.intR 2 (evM LibInt.intR 2 (comp LibInt.intR 2 (cf LibInt.intR [1, 0, 1])) [7, -2, 0, 1])
    = det LibInt.intR (3 + 2) (sylv LibInt.intR 3 [1, 0, 1] [7, -2, 0, 1]) := by rfl

end LibResThreeWay

#print axioms LibResThreeWay.demo_tw1a
#print axioms LibResThreeWay.demo_tw1b
#print axioms LibResThreeWay.demo_tw2a
#print axioms LibResThreeWay.demo_tw2b
