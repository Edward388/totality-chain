/-
  bsd/MonskyCheck31F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 6001 ≤ n ≤ 6200, the lists of
  bsd/MonskyCheck31, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero31F   s₂(n) = 0 for every n in zeroList
    sel_pos31F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck31F
open MonskyCheck MonskyFast

def zeroList : List Nat := [6009, 6011, 6017, 6018, 6019, 6033, 6035, 6042, 6043, 6059, 6067, 6074, 6081, 6091, 6097, 6099, 6105, 6107, 6114, 6115, 6122, 6130, 6131, 6153, 6154, 6162, 6163, 6170, 6179, 6193, 6194, 6195]
def posList : List (Nat × Nat) := [(6001, 4), (6002, 2), (6005, 3), (6006, 1), (6007, 1), (6010, 2), (6013, 1), (6014, 3), (6015, 1), (6022, 1), (6023, 1), (6026, 2), (6029, 1), (6031, 1), (6034, 2), (6037, 1), (6038, 1), (6041, 2), (6045, 1), (6046, 1), (6047, 1), (6049, 2), (6051, 2), (6053, 1), (6054, 3), (6055, 1), (6058, 2), (6061, 1), (6062, 1), (6063, 1), (6065, 2), (6070, 1), (6071, 1), (6073, 2), (6077, 1), (6078, 1), (6079, 1), (6082, 2), (6083, 2), (6085, 1), (6086, 3), (6087, 1), (6089, 2), (6090, 2), (6094, 1), (6095, 1), (6098, 2), (6101, 1), (6103, 3), (6106, 2), (6109, 1), (6110, 1), (6113, 2), (6117, 1), (6118, 1), (6119, 1), (6121, 2), (6123, 2), (6126, 1), (6127, 1), (6133, 1), (6134, 1), (6135, 3), (6139, 2), (6141, 1), (6142, 1), (6143, 1), (6145, 2), (6146, 2), (6149, 1), (6151, 1), (6155, 2), (6157, 1), (6158, 1), (6159, 1), (6161, 2), (6166, 1), (6167, 1), (6169, 2), (6173, 1), (6177, 2), (6178, 2), (6181, 1), (6182, 1), (6185, 2), (6186, 2), (6187, 2), (6189, 1), (6190, 1), (6191, 1), (6197, 1), (6198, 3), (6199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero31F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos31F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck31F

#print axioms MonskyCheck31F.sel_zero31F
#print axioms MonskyCheck31F.sel_pos31F
