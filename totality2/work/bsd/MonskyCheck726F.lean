/-
  bsd/MonskyCheck726F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 145001 ≤ n ≤ 145200, the lists of
  bsd/MonskyCheck726, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero726F   s₂(n) = 0 for every n in zeroList
    sel_pos726F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck726F
open MonskyCheck MonskyFast

def zeroList : List Nat := [145001, 145027, 145034, 145043, 145057, 145058, 145059, 145065, 145066, 145067, 145074, 145081, 145082, 145083, 145091, 145099, 145106, 145113, 145115, 145131, 145137, 145139, 145145, 145146, 145147, 145155, 145163, 145169, 145186, 145194]
def posList : List (Nat × Nat) := [(145003, 2), (145005, 1), (145006, 1), (145007, 1), (145009, 2), (145010, 2), (145011, 2), (145013, 1), (145014, 3), (145015, 1), (145018, 2), (145019, 2), (145021, 1), (145022, 1), (145023, 1), (145029, 1), (145030, 1), (145031, 1), (145033, 2), (145037, 1), (145038, 1), (145039, 1), (145041, 2), (145042, 2), (145045, 3), (145046, 1), (145047, 1), (145049, 2), (145051, 2), (145054, 1), (145055, 1), (145061, 1), (145063, 1), (145069, 1), (145070, 1), (145073, 2), (145077, 1), (145085, 1), (145086, 1), (145087, 1), (145090, 2), (145093, 1), (145094, 1), (145095, 1), (145097, 2), (145101, 1), (145102, 1), (145103, 1), (145105, 2), (145109, 1), (145110, 1), (145117, 1), (145118, 1), (145121, 2), (145123, 2), (145126, 1), (145127, 1), (145129, 2), (145130, 2), (145133, 1), (145135, 1), (145141, 1), (145142, 1), (145149, 1), (145151, 1), (145153, 2), (145154, 2), (145157, 1), (145158, 1), (145159, 3), (145162, 2), (145165, 1), (145166, 3), (145167, 1), (145173, 3), (145174, 1), (145177, 2), (145178, 2), (145181, 1), (145182, 1), (145183, 3), (145185, 2), (145189, 1), (145190, 1), (145191, 1), (145193, 2), (145195, 4), (145198, 1), (145199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero726F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos726F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck726F

#print axioms MonskyCheck726F.sel_zero726F
#print axioms MonskyCheck726F.sel_pos726F
