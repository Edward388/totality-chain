/-
  bsd/MonskyCheck1091F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 218001 ≤ n ≤ 218200, the lists of
  bsd/MonskyCheck1091, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1091F   s₂(n) = 0 for every n in zeroList
    sel_pos1091F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1091F
open MonskyCheck MonskyFast

def zeroList : List Nat := [218003, 218009, 218018, 218026, 218027, 218035, 218051, 218058, 218066, 218067, 218073, 218074, 218083, 218090, 218091, 218107, 218114, 218121, 218122, 218123, 218129, 218131, 218139, 218145, 218154, 218155, 218170, 218171, 218177, 218185, 218186, 218193]
def posList : List (Nat × Nat) := [(218002, 2), (218005, 1), (218006, 1), (218011, 2), (218013, 1), (218014, 1), (218015, 1), (218017, 2), (218019, 2), (218021, 1), (218022, 1), (218023, 1), (218029, 1), (218030, 1), (218031, 1), (218033, 2), (218037, 1), (218038, 1), (218039, 3), (218041, 2), (218045, 3), (218046, 1), (218047, 1), (218049, 2), (218053, 1), (218054, 1), (218055, 1), (218057, 2), (218059, 2), (218062, 1), (218063, 1), (218065, 2), (218069, 1), (218071, 1), (218077, 1), (218078, 1), (218081, 2), (218082, 2), (218085, 1), (218086, 1), (218087, 1), (218093, 1), (218094, 1), (218095, 1), (218098, 2), (218101, 1), (218102, 1), (218103, 1), (218105, 4), (218109, 1), (218110, 1), (218111, 1), (218113, 2), (218117, 1), (218118, 1), (218119, 1), (218126, 1), (218127, 1), (218130, 2), (218134, 1), (218135, 1), (218137, 2), (218138, 2), (218141, 1), (218143, 1), (218146, 2), (218149, 1), (218153, 2), (218157, 1), (218158, 1), (218159, 1), (218161, 2), (218162, 2), (218165, 1), (218166, 1), (218167, 1), (218173, 1), (218174, 1), (218181, 1), (218183, 3), (218189, 1), (218190, 1), (218191, 1), (218194, 2), (218198, 1), (218199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1091F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1091F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1091F

#print axioms MonskyCheck1091F.sel_zero1091F
#print axioms MonskyCheck1091F.sel_pos1091F
