/-
  T330 piece 3626. found/Pnp3626 -- H67 route (i), step 8f-8f (path P6, wrapping): the seedless decider program does
  not depend on its call budgets.
  The blocks of the seedless decider (Sl3585) ignore the budget arguments, so decProgH with any budgets is the same
  program as decProgH with all budgets 0 (dec_indep), and its end point zH is the same (zH_indep). So one fixed program
  serves every input length, as the promise decider UDecP (Pnp3623) asks.
    * dec_indep, zH_indep.
  CIC dependence: none.
-/
import found.Sn3576
namespace Found.Pnp3626
set_option autoImplicit false
open Found.Pnp20 (Ins)
open Found.Sn3553 (decProgH zH)

theorem dec_indep (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) :
    decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO = decProgH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO := rfl

theorem zH_indep (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) :
    zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO = zH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO := rfl

end Found.Pnp3626

#print axioms Found.Pnp3626.dec_indep
#print axioms Found.Pnp3626.zH_indep
