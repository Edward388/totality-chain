/-
  bsd/MonskyCheck86F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 17001 ≤ n ≤ 17200, the lists of
  bsd/MonskyCheck86, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero86F   s₂(n) = 0 for every n in zeroList
    sel_pos86F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck86F
open MonskyCheck MonskyFast

def zeroList : List Nat := [17002, 17011, 17018, 17027, 17034, 17035, 17043, 17049, 17058, 17081, 17083, 17090, 17097, 17099, 17106, 17107, 17115, 17123, 17130, 17131, 17139, 17146, 17147, 17155, 17162, 17169, 17170, 17171, 17178, 17185, 17186, 17187, 17193, 17194]
def posList : List (Nat × Nat) := [(17005, 1), (17006, 1), (17007, 1), (17009, 2), (17013, 1), (17014, 1), (17015, 3), (17017, 2), (17021, 1), (17022, 1), (17023, 1), (17026, 2), (17029, 1), (17030, 1), (17031, 1), (17033, 2), (17038, 1), (17039, 1), (17041, 2), (17042, 2), (17045, 1), (17047, 1), (17053, 1), (17054, 1), (17057, 2), (17059, 2), (17062, 1), (17063, 1), (17065, 2), (17066, 2), (17067, 2), (17070, 1), (17071, 1), (17074, 2), (17077, 1), (17078, 1), (17079, 1), (17085, 1), (17086, 1), (17087, 1), (17089, 2), (17093, 1), (17094, 1), (17095, 1), (17098, 2), (17102, 1), (17103, 1), (17105, 2), (17110, 1), (17111, 1), (17113, 2), (17114, 2), (17117, 1), (17119, 3), (17121, 2), (17122, 2), (17126, 1), (17129, 2), (17133, 1), (17134, 1), (17135, 1), (17137, 2), (17138, 2), (17141, 1), (17142, 3), (17143, 1), (17149, 1), (17151, 1), (17153, 2), (17157, 1), (17158, 1), (17159, 1), (17165, 1), (17166, 1), (17167, 1), (17173, 1), (17174, 1), (17177, 2), (17179, 2), (17183, 1), (17189, 1), (17191, 1), (17195, 2), (17197, 3), (17198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero86F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos86F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck86F

#print axioms MonskyCheck86F.sel_zero86F
#print axioms MonskyCheck86F.sel_pos86F
