/-
  bsd/MonskyCheck266F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 53001 ≤ n ≤ 53200, the lists of
  bsd/MonskyCheck266, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero266F   s₂(n) = 0 for every n in zeroList
    sel_pos266F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck266F
open MonskyCheck MonskyFast

def zeroList : List Nat := [53002, 53003, 53009, 53011, 53034, 53035, 53041, 53042, 53043, 53049, 53051, 53058, 53083, 53090, 53098, 53106, 53114, 53121, 53130, 53131, 53146, 53147, 53169, 53170, 53171, 53178, 53185, 53186, 53187, 53194]
def posList : List (Nat × Nat) := [(53005, 3), (53006, 1), (53007, 1), (53013, 1), (53014, 1), (53015, 1), (53017, 2), (53021, 3), (53022, 1), (53023, 3), (53026, 2), (53027, 2), (53029, 1), (53030, 1), (53031, 1), (53033, 2), (53038, 3), (53039, 1), (53047, 1), (53053, 1), (53054, 3), (53057, 2), (53059, 2), (53061, 1), (53062, 3), (53063, 3), (53065, 2), (53069, 1), (53070, 1), (53071, 3), (53074, 2), (53077, 1), (53078, 1), (53079, 1), (53081, 2), (53085, 1), (53086, 1), (53087, 1), (53089, 2), (53093, 1), (53094, 1), (53095, 1), (53097, 2), (53099, 2), (53101, 1), (53102, 1), (53103, 1), (53105, 2), (53107, 2), (53110, 1), (53111, 1), (53113, 2), (53115, 2), (53117, 1), (53122, 2), (53123, 2), (53126, 1), (53129, 2), (53133, 1), (53134, 3), (53135, 1), (53137, 2), (53139, 2), (53141, 1), (53142, 1), (53143, 1), (53149, 1), (53151, 1), (53153, 2), (53155, 2), (53157, 1), (53158, 1), (53159, 3), (53161, 2), (53162, 2), (53166, 1), (53167, 1), (53173, 1), (53174, 1), (53177, 2), (53179, 2), (53182, 1), (53183, 1), (53189, 1), (53191, 1), (53193, 2), (53195, 2), (53197, 1), (53198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero266F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos266F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck266F

#print axioms MonskyCheck266F.sel_zero266F
#print axioms MonskyCheck266F.sel_pos266F
