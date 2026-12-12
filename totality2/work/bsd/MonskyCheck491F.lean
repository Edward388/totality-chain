/-
  bsd/MonskyCheck491F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 98001 ≤ n ≤ 98200, the lists of
  bsd/MonskyCheck491, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero491F   s₂(n) = 0 for every n in zeroList
    sel_pos491F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck491F
open MonskyCheck MonskyFast

def zeroList : List Nat := [98002, 98011, 98026, 98027, 98034, 98043, 98058, 98059, 98065, 98074, 98083, 98090, 98097, 98099, 98105, 98107, 98121, 98122, 98123, 98130, 98138, 98153, 98155, 98170, 98178, 98179, 98187, 98193, 98194]
def posList : List (Nat × Nat) := [(98003, 2), (98005, 1), (98006, 1), (98007, 1), (98009, 2), (98013, 1), (98014, 3), (98015, 1), (98017, 2), (98018, 2), (98021, 1), (98023, 1), (98029, 1), (98030, 1), (98031, 1), (98033, 2), (98035, 2), (98038, 1), (98039, 1), (98041, 2), (98042, 2), (98045, 3), (98047, 1), (98051, 2), (98053, 1), (98054, 1), (98057, 2), (98061, 1), (98062, 1), (98063, 3), (98066, 2), (98067, 2), (98069, 3), (98070, 1), (98071, 1), (98077, 1), (98078, 1), (98079, 1), (98081, 2), (98085, 1), (98086, 1), (98087, 1), (98089, 2), (98093, 1), (98094, 1), (98095, 1), (98101, 1), (98102, 1), (98103, 1), (98106, 2), (98110, 1), (98111, 1), (98113, 2), (98114, 2), (98115, 2), (98117, 1), (98119, 1), (98126, 1), (98129, 2), (98133, 1), (98134, 1), (98135, 1), (98137, 2), (98139, 2), (98141, 1), (98142, 1), (98143, 1), (98146, 2), (98149, 1), (98151, 1), (98157, 1), (98158, 1), (98159, 3), (98161, 2), (98162, 2), (98165, 1), (98166, 1), (98167, 1), (98169, 2), (98171, 2), (98173, 1), (98174, 1), (98177, 2), (98182, 1), (98183, 3), (98185, 2), (98186, 2), (98191, 1), (98195, 2), (98197, 1), (98198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero491F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos491F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck491F

#print axioms MonskyCheck491F.sel_zero491F
#print axioms MonskyCheck491F.sel_pos491F
