/-
  bsd/MonskyCheck291F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 58001 ≤ n ≤ 58200, the lists of
  bsd/MonskyCheck291, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero291F   s₂(n) = 0 for every n in zeroList
    sel_pos291F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck291F
open MonskyCheck MonskyFast

def zeroList : List Nat := [58002, 58026, 58027, 58033, 58042, 58043, 58051, 58058, 58067, 58074, 58083, 58098, 58099, 58130, 58137, 58138, 58139, 58146, 58147, 58154, 58155, 58161, 58162, 58170, 58171, 58178, 58179, 58187, 58195]
def posList : List (Nat × Nat) := [(58001, 2), (58003, 2), (58006, 1), (58007, 1), (58009, 2), (58010, 2), (58011, 2), (58013, 1), (58015, 3), (58017, 2), (58018, 2), (58019, 2), (58021, 3), (58022, 1), (58030, 1), (58031, 1), (58034, 2), (58035, 2), (58037, 1), (58038, 1), (58039, 3), (58045, 1), (58046, 1), (58047, 1), (58049, 2), (58053, 1), (58054, 1), (58055, 1), (58057, 2), (58061, 1), (58062, 1), (58063, 1), (58066, 2), (58069, 1), (58070, 1), (58071, 1), (58073, 2), (58078, 3), (58079, 3), (58082, 4), (58085, 1), (58087, 1), (58090, 2), (58091, 2), (58093, 3), (58094, 3), (58097, 2), (58101, 1), (58102, 1), (58103, 1), (58105, 2), (58106, 2), (58107, 2), (58109, 1), (58110, 1), (58111, 1), (58115, 2), (58117, 1), (58118, 1), (58119, 1), (58123, 4), (58126, 1), (58127, 1), (58129, 2), (58133, 1), (58134, 1), (58135, 1), (58141, 3), (58142, 3), (58143, 1), (58145, 4), (58151, 1), (58153, 2), (58157, 1), (58159, 1), (58165, 1), (58166, 1), (58169, 2), (58173, 1), (58174, 1), (58177, 2), (58181, 3), (58182, 3), (58183, 1), (58186, 2), (58189, 1), (58191, 1), (58193, 2), (58197, 1), (58198, 1), (58199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero291F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos291F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck291F

#print axioms MonskyCheck291F.sel_zero291F
#print axioms MonskyCheck291F.sel_pos291F
