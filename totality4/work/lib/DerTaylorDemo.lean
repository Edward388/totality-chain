/-
  lib/DerTaylorDemo.lean — T46 shared library: integer instances of lib/ResShiftGen and lib/DerTaylor.
    demo_rsg     Res(x^2 + 1, x + 2) = Res((x + 3)^2 + 1, x + 5), both equal to 5
    demo_ds      Disc((x − 2)^3 − 1) = Disc(x^3 − 1) = 27 (as Res(f, f'))
    demo_rso     Res(x^2 + 1, (x + 3) + 2) = Res((x − 3)^2 + 1, x + 2)
  Lean 4 core only, no axioms.
-/
import lib.DerTaylor

namespace LibDerTaylorDemo
open DetChain LibDet LibSylvRes LibTaylorShift LibPolyDer

theorem demo_rsg_val : det LibInt.intR 3 (sylv LibInt.intR 1 [1, 0, 1] [2, 1]) = 5 := by rfl

theorem demo_rsg : det LibInt.intR 3 (sylv LibInt.intR 1 (taylor LibInt.intR 3 [1, 0, 1]) (taylor LibInt.intR 3 [2, 1])) = 5 :=
  (LibResShiftGen.res_shift_gen LibInt.intR 1 1 [1, 0, 1] [2, 1] rfl rfl (Nat.le_refl 2) 3).trans demo_rsg_val

theorem demo_ds_val : det LibInt.intR 5 (sylv LibInt.intR 2 [-1, 0, 0, 1] (der LibInt.intR [-1, 0, 0, 1])) = 27 := by rfl

theorem demo_ds : det LibInt.intR 5 (sylv LibInt.intR 2 (taylor LibInt.intR (-2) [-1, 0, 0, 1])
    (der LibInt.intR (taylor LibInt.intR (-2) [-1, 0, 0, 1]))) = 27 :=
  (LibDerTaylor.disc_shift LibInt.intR 2 [-1, 0, 0, 1] rfl rfl (-2)).trans demo_ds_val

theorem demo_rso : det LibInt.intR 3 (sylv LibInt.intR 1 [1, 0, 1] (taylor LibInt.intR 3 [2, 1]))
    = det LibInt.intR 3 (sylv LibInt.intR 1 (taylor LibInt.intR (LibInt.intR.neg 3) [1, 0, 1]) [2, 1]) :=
  LibDerTaylor.res_shift_one LibInt.intR 1 1 [1, 0, 1] [2, 1] rfl rfl (Nat.le_refl 2) 3

end LibDerTaylorDemo

#print axioms LibDerTaylorDemo.demo_rsg_val
#print axioms LibDerTaylorDemo.demo_rsg
#print axioms LibDerTaylorDemo.demo_ds_val
#print axioms LibDerTaylorDemo.demo_ds
#print axioms LibDerTaylorDemo.demo_rso
