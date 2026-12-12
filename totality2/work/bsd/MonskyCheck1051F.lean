/-
  bsd/MonskyCheck1051F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 210001 ≤ n ≤ 210200, the lists of
  bsd/MonskyCheck1051, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1051F   s₂(n) = 0 for every n in zeroList
    sel_pos1051F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1051F
open MonskyCheck MonskyFast

def zeroList : List Nat := [210001, 210002, 210003, 210009, 210011, 210019, 210026, 210034, 210041, 210043, 210057, 210058, 210073, 210074, 210083, 210089, 210090, 210098, 210099, 210106, 210107, 210115, 210121, 210122, 210130, 210131, 210138, 210139, 210146, 210147, 210153, 210162, 210163, 210170, 210171, 210178, 210185, 210187]
def posList : List (Nat × Nat) := [(210005, 1), (210007, 1), (210010, 2), (210017, 2), (210018, 2), (210021, 1), (210022, 1), (210023, 1), (210027, 2), (210029, 1), (210030, 1), (210031, 1), (210035, 2), (210037, 1), (210038, 1), (210039, 3), (210045, 1), (210046, 1), (210047, 1), (210049, 2), (210053, 1), (210054, 1), (210055, 1), (210059, 2), (210061, 1), (210062, 1), (210065, 2), (210066, 2), (210070, 1), (210071, 1), (210077, 1), (210079, 1), (210081, 2), (210082, 2), (210085, 1), (210086, 1), (210091, 2), (210093, 1), (210094, 1), (210095, 1), (210097, 2), (210101, 1), (210109, 1), (210110, 1), (210111, 1), (210113, 2), (210117, 1), (210118, 1), (210119, 1), (210126, 1), (210127, 1), (210129, 2), (210133, 1), (210134, 1), (210135, 1), (210137, 4), (210142, 1), (210143, 1), (210145, 2), (210149, 1), (210151, 3), (210154, 2), (210155, 2), (210157, 1), (210158, 1), (210165, 1), (210166, 1), (210167, 3), (210169, 2), (210173, 1), (210174, 1), (210179, 2), (210181, 1), (210182, 1), (210183, 1), (210189, 1), (210190, 1), (210191, 1), (210193, 2), (210194, 2), (210197, 1), (210198, 1), (210199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero1051F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1051F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1051F

#print axioms MonskyCheck1051F.sel_zero1051F
#print axioms MonskyCheck1051F.sel_pos1051F
