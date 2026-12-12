/-
  bsd/MonskyCheck276F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 55001 ≤ n ≤ 55200, the lists of
  bsd/MonskyCheck276, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero276F   s₂(n) = 0 for every n in zeroList
    sel_pos276F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck276F
open MonskyCheck MonskyFast

def zeroList : List Nat := [55002, 55003, 55010, 55011, 55018, 55033, 55041, 55051, 55059, 55067, 55081, 55082, 55083, 55105, 55106, 55113, 55114, 55115, 55121, 55122, 55123, 55130, 55131, 55137, 55138, 55146, 55147, 55155, 55162, 55163, 55169, 55171, 55178, 55187, 55194, 55195]
def posList : List (Nat × Nat) := [(55001, 2), (55005, 1), (55006, 3), (55007, 1), (55009, 2), (55013, 1), (55014, 1), (55015, 1), (55019, 2), (55021, 1), (55022, 1), (55023, 1), (55029, 1), (55030, 1), (55031, 1), (55034, 2), (55037, 1), (55038, 1), (55039, 3), (55042, 2), (55043, 2), (55045, 3), (55046, 3), (55047, 1), (55049, 2), (55054, 1), (55057, 2), (55058, 2), (55061, 1), (55063, 1), (55065, 2), (55066, 2), (55069, 1), (55070, 1), (55073, 2), (55074, 2), (55077, 1), (55078, 1), (55079, 1), (55085, 1), (55086, 1), (55087, 3), (55090, 2), (55091, 2), (55093, 3), (55095, 1), (55097, 2), (55099, 2), (55101, 1), (55102, 1), (55103, 1), (55109, 1), (55110, 3), (55111, 1), (55117, 1), (55118, 1), (55119, 1), (55126, 1), (55127, 1), (55129, 2), (55133, 3), (55135, 1), (55139, 2), (55141, 1), (55142, 1), (55145, 4), (55149, 1), (55151, 1), (55153, 2), (55154, 2), (55157, 1), (55158, 1), (55159, 1), (55165, 1), (55166, 1), (55167, 1), (55173, 1), (55177, 2), (55181, 1), (55182, 1), (55183, 1), (55185, 2), (55186, 2), (55189, 3), (55190, 1), (55191, 1), (55193, 2), (55198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero276F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos276F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck276F

#print axioms MonskyCheck276F.sel_zero276F
#print axioms MonskyCheck276F.sel_pos276F
