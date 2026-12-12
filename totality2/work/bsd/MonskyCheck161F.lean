/-
  bsd/MonskyCheck161F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 32001 ≤ n ≤ 32200, the lists of
  bsd/MonskyCheck161, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero161F   s₂(n) = 0 for every n in zeroList
    sel_pos161F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck161F
open MonskyCheck MonskyFast

def zeroList : List Nat := [32001, 32003, 32011, 32019, 32027, 32035, 32043, 32051, 32059, 32073, 32082, 32083, 32091, 32098, 32099, 32107, 32115, 32122, 32123, 32131, 32138, 32145, 32147, 32153, 32162, 32169, 32170, 32178, 32179, 32195]
def posList : List (Nat × Nat) := [(32002, 2), (32005, 1), (32006, 1), (32007, 1), (32009, 2), (32010, 2), (32014, 1), (32015, 1), (32017, 2), (32018, 2), (32021, 1), (32023, 3), (32026, 2), (32029, 1), (32030, 1), (32033, 2), (32034, 2), (32037, 1), (32038, 3), (32039, 3), (32042, 2), (32045, 1), (32047, 3), (32053, 1), (32054, 1), (32055, 1), (32057, 2), (32061, 1), (32062, 1), (32063, 1), (32066, 2), (32069, 1), (32070, 1), (32071, 1), (32074, 2), (32077, 1), (32078, 1), (32081, 2), (32086, 1), (32087, 1), (32089, 2), (32090, 2), (32093, 1), (32097, 2), (32101, 1), (32102, 1), (32105, 2), (32106, 2), (32109, 1), (32111, 1), (32113, 4), (32114, 2), (32117, 1), (32118, 1), (32119, 1), (32126, 1), (32127, 1), (32133, 1), (32134, 1), (32135, 1), (32137, 2), (32141, 1), (32142, 1), (32143, 1), (32146, 2), (32149, 3), (32151, 1), (32154, 2), (32155, 2), (32158, 3), (32159, 1), (32161, 2), (32163, 2), (32165, 1), (32167, 1), (32171, 2), (32173, 1), (32174, 1), (32177, 2), (32181, 1), (32182, 1), (32183, 1), (32185, 2), (32187, 2), (32189, 1), (32190, 1), (32191, 1), (32194, 2), (32197, 1), (32198, 1), (32199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero161F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos161F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck161F

#print axioms MonskyCheck161F.sel_zero161F
#print axioms MonskyCheck161F.sel_pos161F
