/-
  lib/NormResDemo.lean — T46 shared library: Int checks of det g(C_f) = ((−1)^m)^k Res(f, g) for g that do not
  split over Int (the split case is lib/NormComp.norm_res), all by rfl.
    demo_nr1   f = x² − 2, g = x³ + 1            det g(C_f) = Res(f, g) = −7
    demo_nr2   f = x³ − x − 1, g = x² + 1        det g(C_f) = Res(f, g)
    demo_nr3   f = x² + 1, g = x² + x + 1        det g(C_f) = Res(f, g)
  Lean 4 core only, no axioms.
-/
import lib.NormComp

namespace LibNormResDemo
open DetChain LibDet LibSylvRes LibDetCompanion LibDetEigOps

theorem demo_nr1 : det LibInt.intR 2 (evM LibInt.intR 2 (comp LibInt.intR 2 (cf LibInt.intR [-2, 0, 1])) [1, 0, 0, 1])
    = det LibInt.intR (3 + 2) (sylv LibInt.intR 3 [-2, 0, 1] [1, 0, 0, 1]) := by rfl

theorem demo_nr1v : det LibInt.intR (3 + 2) (sylv LibInt.intR 3 [-2, 0, 1] [1, 0, 0, 1]) = -7 := by rfl

theorem demo_nr2 : det LibInt.intR 3 (evM LibInt.intR 3 (comp LibInt.intR 3 (cf LibInt.intR [-1, -1, 0, 1])) [1, 0, 1])
    = det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [-1, -1, 0, 1] [1, 0, 1]) := by rfl

theorem demo_nr3 : det LibInt.intR 2 (evM LibInt.intR 2 (comp LibInt.intR 2 (cf LibInt.intR [1, 0, 1])) [1, 1, 1])
    = det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [1, 0, 1] [1, 1, 1]) := by rfl

end LibNormResDemo

#print axioms LibNormResDemo.demo_nr1
#print axioms LibNormResDemo.demo_nr1v
#print axioms LibNormResDemo.demo_nr2
#print axioms LibNormResDemo.demo_nr3
