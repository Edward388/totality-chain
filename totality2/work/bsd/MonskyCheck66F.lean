/-
  bsd/MonskyCheck66F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 13001 ≤ n ≤ 13200, the lists of
  bsd/MonskyCheck66, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero66F   s₂(n) = 0 for every n in zeroList
    sel_pos66F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck66F
open MonskyCheck MonskyFast

def zeroList : List Nat := [13002, 13003, 13010, 13011, 13017, 13018, 13026, 13027, 13035, 13043, 13057, 13066, 13067, 13074, 13089, 13090, 13091, 13098, 13099, 13107, 13115, 13129, 13130, 13146, 13147, 13155, 13161, 13162, 13163, 13170, 13171, 13178, 13186, 13187]
def posList : List (Nat × Nat) := [(13001, 2), (13006, 1), (13007, 1), (13009, 2), (13015, 1), (13019, 2), (13021, 1), (13022, 3), (13029, 1), (13030, 1), (13031, 1), (13033, 2), (13037, 1), (13038, 1), (13039, 3), (13042, 2), (13045, 3), (13046, 1), (13047, 1), (13049, 2), (13051, 2), (13053, 1), (13054, 1), (13055, 1), (13058, 2), (13061, 1), (13062, 1), (13063, 1), (13065, 2), (13069, 1), (13070, 1), (13071, 1), (13073, 4), (13078, 1), (13079, 1), (13081, 2), (13082, 2), (13085, 1), (13087, 1), (13093, 1), (13094, 1), (13097, 2), (13101, 1), (13102, 1), (13103, 1), (13105, 2), (13106, 2), (13109, 1), (13110, 1), (13111, 3), (13114, 2), (13117, 1), (13118, 1), (13119, 1), (13121, 2), (13123, 2), (13126, 1), (13127, 1), (13133, 1), (13134, 1), (13135, 3), (13137, 2), (13138, 2), (13139, 2), (13141, 3), (13142, 1), (13143, 3), (13145, 2), (13151, 1), (13153, 2), (13154, 2), (13157, 1), (13159, 1), (13165, 1), (13166, 1), (13169, 2), (13173, 1), (13174, 1), (13177, 2), (13179, 2), (13183, 1), (13190, 1), (13191, 1), (13193, 2), (13195, 2), (13197, 1), (13198, 1), (13199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero66F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos66F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck66F

#print axioms MonskyCheck66F.sel_zero66F
#print axioms MonskyCheck66F.sel_pos66F
