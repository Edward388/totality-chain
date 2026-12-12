/-
  bsd/MonskyCheck46F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 9001 ≤ n ≤ 9200, the lists of
  bsd/MonskyCheck46, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero46F   s₂(n) = 0 for every n in zeroList
    sel_pos46F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck46F
open MonskyCheck MonskyFast

def zeroList : List Nat := [9002, 9010, 9011, 9019, 9033, 9034, 9042, 9043, 9051, 9057, 9059, 9067, 9073, 9074, 9082, 9091, 9097, 9098, 9105, 9106, 9107, 9115, 9123, 9129, 9130, 9138, 9139, 9146, 9177, 9178, 9179, 9185, 9186, 9187, 9194, 9195]
def posList : List (Nat × Nat) := [(9001, 2), (9003, 2), (9005, 3), (9006, 1), (9007, 1), (9013, 1), (9014, 1), (9015, 3), (9017, 2), (9021, 3), (9022, 1), (9023, 3), (9026, 2), (9029, 1), (9030, 1), (9031, 1), (9035, 2), (9037, 1), (9038, 1), (9039, 1), (9041, 2), (9046, 1), (9047, 1), (9049, 2), (9053, 1), (9055, 1), (9058, 2), (9061, 1), (9062, 1), (9066, 2), (9069, 1), (9070, 1), (9071, 1), (9077, 3), (9078, 1), (9079, 3), (9083, 2), (9085, 1), (9086, 1), (9087, 1), (9089, 2), (9093, 1), (9094, 1), (9095, 1), (9101, 1), (9102, 1), (9103, 1), (9109, 1), (9110, 1), (9111, 1), (9113, 2), (9118, 3), (9119, 1), (9121, 2), (9122, 2), (9127, 1), (9131, 2), (9133, 1), (9134, 1), (9137, 2), (9141, 1), (9142, 1), (9143, 3), (9145, 2), (9147, 2), (9149, 1), (9151, 1), (9154, 2), (9155, 2), (9157, 1), (9158, 1), (9159, 1), (9161, 2), (9165, 1), (9166, 1), (9167, 1), (9169, 2), (9170, 2), (9173, 1), (9174, 3), (9181, 1), (9182, 1), (9183, 1), (9190, 1), (9191, 1), (9193, 2), (9197, 1), (9199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero46F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos46F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck46F

#print axioms MonskyCheck46F.sel_zero46F
#print axioms MonskyCheck46F.sel_pos46F
