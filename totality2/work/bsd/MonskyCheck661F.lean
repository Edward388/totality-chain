/-
  bsd/MonskyCheck661F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 132001 ≤ n ≤ 132200, the lists of
  bsd/MonskyCheck661, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero661F   s₂(n) = 0 for every n in zeroList
    sel_pos661F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck661F
open MonskyCheck MonskyFast

def zeroList : List Nat := [132002, 132010, 132018, 132019, 132026, 132027, 132035, 132041, 132042, 132043, 132058, 132059, 132067, 132074, 132081, 132090, 132105, 132106, 132115, 132121, 132122, 132130, 132139, 132154, 132161, 132162, 132170, 132177, 132179, 132187, 132193, 132194, 132195]
def posList : List (Nat × Nat) := [(132001, 2), (132005, 1), (132007, 1), (132009, 2), (132013, 1), (132014, 1), (132015, 1), (132017, 4), (132022, 3), (132029, 1), (132031, 1), (132033, 2), (132034, 2), (132038, 1), (132045, 1), (132046, 3), (132047, 1), (132049, 2), (132051, 2), (132053, 1), (132054, 1), (132061, 3), (132062, 3), (132063, 1), (132065, 2), (132069, 1), (132070, 1), (132071, 1), (132077, 1), (132078, 1), (132079, 1), (132082, 2), (132083, 2), (132085, 1), (132086, 1), (132087, 1), (132089, 2), (132091, 2), (132094, 1), (132095, 1), (132097, 2), (132099, 2), (132101, 1), (132103, 1), (132107, 2), (132109, 1), (132110, 1), (132113, 2), (132114, 2), (132117, 1), (132118, 1), (132119, 1), (132123, 2), (132127, 1), (132131, 2), (132133, 1), (132134, 1), (132135, 1), (132137, 2), (132141, 1), (132142, 1), (132143, 1), (132145, 2), (132146, 2), (132149, 1), (132151, 1), (132155, 2), (132157, 1), (132159, 1), (132163, 2), (132166, 1), (132167, 3), (132169, 2), (132171, 2), (132173, 1), (132178, 2), (132181, 3), (132182, 1), (132185, 2), (132186, 2), (132189, 1), (132190, 1), (132191, 1), (132197, 3), (132198, 1), (132199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero661F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos661F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck661F

#print axioms MonskyCheck661F.sel_zero661F
#print axioms MonskyCheck661F.sel_pos661F
