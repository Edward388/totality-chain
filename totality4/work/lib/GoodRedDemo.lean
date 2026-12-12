/-
  lib/GoodRedDemo.lean — T46 shared library: Int instances for lib/GoodRed and lib/ResShiftConst.
    demo_disc4    Res(x² + 1, 2x) = 4 over Int, so its image in Z/p is nonzero for every odd p, e.g. p = 5
    demo_mod5     4 mod 5 ≠ 0 (decide on Int)
    demo_shift9   Res(x² + 1, x² + 1 + 3) = 3² = 9 = ((−1)²)² 3²   (lib/ResShiftConst.res_add_const)
  Lean 4 core only, no axioms.
-/
import lib.GoodRed
import lib.ResShiftConst

namespace LibGoodRedDemo
open DetChain LibRing LibDet LibPoly LibSylvRes LibPolyDer LibResSwap

theorem demo_disc4 : det LibInt.intR (1 + (1 + 1)) (sylv LibInt.intR 1 [1, 0, 1] (der LibInt.intR [1, 0, 1])) = 4 := by rfl

theorem demo_mod5 : (4 : Int) % 5 ≠ 0 := by decide

theorem demo_shift9 : det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [1, 0, 1] (addP LibInt.intR [3] [1, 0, 1]))
    = LibInt.intR.mul (pw LibInt.intR (sg LibInt.intR 2) 2) (pw LibInt.intR 3 2) :=
  LibResShiftConst.res_add_const LibInt.intR 2 [1, 0, 1] rfl rfl 3

end LibGoodRedDemo

#print axioms LibGoodRedDemo.demo_disc4
#print axioms LibGoodRedDemo.demo_mod5
#print axioms LibGoodRedDemo.demo_shift9
