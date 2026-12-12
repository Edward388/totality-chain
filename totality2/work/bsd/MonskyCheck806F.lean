/-
  bsd/MonskyCheck806F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 161001 ≤ n ≤ 161200, the lists of
  bsd/MonskyCheck806, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero806F   s₂(n) = 0 for every n in zeroList
    sel_pos806F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck806F
open MonskyCheck MonskyFast

def zeroList : List Nat := [161002, 161027, 161034, 161035, 161043, 161058, 161059, 161067, 161083, 161090, 161097, 161098, 161099, 161105, 161114, 161115, 161121, 161122, 161123, 161129, 161139, 161147, 161155, 161162, 161170, 161177, 161178, 161179, 161186, 161193, 161194, 161195]
def posList : List (Nat × Nat) := [(161003, 2), (161005, 1), (161007, 1), (161009, 2), (161011, 2), (161013, 1), (161015, 1), (161017, 2), (161018, 2), (161021, 1), (161022, 1), (161023, 3), (161026, 2), (161029, 1), (161030, 1), (161031, 1), (161033, 2), (161038, 3), (161039, 1), (161041, 4), (161042, 2), (161045, 3), (161047, 1), (161049, 2), (161053, 1), (161054, 1), (161061, 1), (161062, 1), (161065, 2), (161066, 2), (161069, 1), (161070, 1), (161071, 1), (161074, 2), (161077, 1), (161078, 3), (161079, 1), (161081, 2), (161085, 1), (161086, 3), (161087, 1), (161089, 2), (161093, 1), (161094, 1), (161095, 1), (161101, 1), (161102, 1), (161103, 1), (161106, 2), (161107, 2), (161110, 1), (161111, 1), (161113, 2), (161117, 3), (161119, 3), (161126, 1), (161130, 2), (161131, 2), (161133, 1), (161134, 1), (161135, 3), (161137, 2), (161138, 2), (161141, 1), (161142, 1), (161143, 1), (161146, 2), (161149, 1), (161151, 1), (161153, 2), (161157, 1), (161158, 3), (161159, 1), (161165, 1), (161166, 1), (161167, 1), (161169, 2), (161171, 2), (161173, 1), (161174, 1), (161182, 1), (161183, 1), (161185, 2), (161187, 2), (161189, 1), (161191, 3), (161197, 1), (161198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero806F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos806F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck806F

#print axioms MonskyCheck806F.sel_zero806F
#print axioms MonskyCheck806F.sel_pos806F
