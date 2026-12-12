/-
  bsd/MonskyCheck401F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 80001 ≤ n ≤ 80200, the lists of
  bsd/MonskyCheck401, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero401F   s₂(n) = 0 for every n in zeroList
    sel_pos401F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck401F
open MonskyCheck MonskyFast

def zeroList : List Nat := [80002, 80003, 80009, 80011, 80026, 80033, 80034, 80035, 80041, 80043, 80049, 80051, 80058, 80059, 80074, 80083, 80097, 80098, 80107, 80113, 80122, 80123, 80130, 80131, 80138, 80146, 80147, 80155, 80161, 80162, 80169, 80170, 80171, 80185, 80186, 80187, 80193, 80194, 80195]
def posList : List (Nat × Nat) := [(80005, 3), (80006, 1), (80007, 1), (80013, 1), (80014, 1), (80015, 3), (80018, 2), (80021, 1), (80022, 1), (80023, 1), (80027, 2), (80029, 1), (80030, 1), (80031, 1), (80038, 1), (80039, 1), (80042, 2), (80045, 1), (80047, 1), (80054, 1), (80057, 2), (80061, 1), (80062, 1), (80065, 2), (80067, 2), (80069, 1), (80070, 1), (80071, 1), (80077, 1), (80078, 1), (80079, 1), (80081, 4), (80085, 1), (80086, 1), (80087, 1), (80090, 2), (80093, 3), (80094, 1), (80095, 1), (80099, 2), (80101, 1), (80103, 1), (80105, 2), (80110, 1), (80111, 1), (80114, 2), (80117, 3), (80119, 1), (80121, 2), (80126, 1), (80129, 2), (80133, 1), (80134, 1), (80135, 1), (80137, 2), (80139, 2), (80141, 1), (80149, 1), (80151, 1), (80153, 2), (80157, 1), (80158, 1), (80159, 3), (80165, 1), (80166, 1), (80167, 1), (80173, 1), (80174, 1), (80177, 2), (80178, 2), (80179, 2), (80182, 1), (80183, 1), (80189, 5), (80191, 1), (80197, 1), (80198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero401F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos401F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck401F

#print axioms MonskyCheck401F.sel_zero401F
#print axioms MonskyCheck401F.sel_pos401F
