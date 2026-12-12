/-
  bsd/MonskyCheck391F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 78001 ≤ n ≤ 78200, the lists of
  bsd/MonskyCheck391, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero391F   s₂(n) = 0 for every n in zeroList
    sel_pos391F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck391F
open MonskyCheck MonskyFast

def zeroList : List Nat := [78001, 78002, 78009, 78010, 78011, 78018, 78019, 78026, 78027, 78034, 78035, 78043, 78059, 78074, 78081, 78089, 78099, 78105, 78107, 78139, 78154, 78163, 78169, 78170, 78177, 78179, 78185, 78186]
def posList : List (Nat × Nat) := [(78005, 3), (78006, 1), (78007, 1), (78013, 3), (78014, 1), (78015, 1), (78017, 2), (78022, 1), (78023, 1), (78029, 1), (78031, 1), (78037, 1), (78038, 1), (78041, 2), (78042, 2), (78046, 1), (78047, 3), (78049, 2), (78051, 2), (78053, 1), (78054, 3), (78055, 1), (78058, 2), (78061, 1), (78062, 3), (78063, 1), (78065, 2), (78067, 2), (78069, 1), (78070, 1), (78071, 1), (78073, 2), (78077, 1), (78079, 1), (78082, 2), (78083, 2), (78085, 3), (78086, 1), (78087, 1), (78090, 2), (78091, 2), (78094, 1), (78095, 1), (78097, 2), (78098, 4), (78101, 1), (78103, 1), (78109, 1), (78110, 1), (78113, 2), (78114, 2), (78115, 2), (78117, 1), (78118, 1), (78119, 3), (78121, 2), (78122, 2), (78123, 2), (78126, 1), (78127, 1), (78130, 2), (78131, 2), (78133, 1), (78134, 1), (78135, 3), (78137, 2), (78142, 1), (78143, 1), (78145, 2), (78146, 4), (78149, 1), (78151, 3), (78153, 2), (78157, 1), (78158, 1), (78159, 1), (78161, 2), (78162, 2), (78167, 1), (78171, 2), (78173, 1), (78178, 2), (78181, 3), (78182, 1), (78187, 2), (78189, 1), (78190, 1), (78191, 1), (78193, 2), (78194, 2), (78195, 2), (78197, 1), (78198, 3), (78199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero391F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos391F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck391F

#print axioms MonskyCheck391F.sel_zero391F
#print axioms MonskyCheck391F.sel_pos391F
