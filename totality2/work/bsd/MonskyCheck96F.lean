/-
  bsd/MonskyCheck96F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 19001 ≤ n ≤ 19200, the lists of
  bsd/MonskyCheck96, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero96F   s₂(n) = 0 for every n in zeroList
    sel_pos96F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck96F
open MonskyCheck MonskyFast

def zeroList : List Nat := [19003, 19010, 19018, 19019, 19027, 19049, 19051, 19058, 19059, 19066, 19082, 19099, 19114, 19115, 19122, 19123, 19130, 19131, 19137, 19139, 19145, 19153, 19154, 19155, 19162, 19163, 19171, 19186]
def posList : List (Nat × Nat) := [(19001, 2), (19002, 2), (19005, 1), (19006, 3), (19007, 1), (19009, 2), (19011, 2), (19013, 1), (19014, 3), (19015, 1), (19021, 1), (19022, 1), (19023, 1), (19029, 1), (19030, 1), (19031, 1), (19033, 2), (19034, 2), (19037, 1), (19038, 1), (19039, 3), (19041, 2), (19042, 2), (19043, 2), (19045, 1), (19046, 3), (19047, 1), (19054, 1), (19055, 1), (19057, 2), (19063, 1), (19065, 2), (19067, 2), (19069, 1), (19070, 1), (19073, 2), (19077, 1), (19078, 1), (19079, 1), (19081, 2), (19083, 2), (19085, 1), (19086, 1), (19087, 1), (19090, 2), (19091, 2), (19093, 1), (19094, 1), (19095, 1), (19101, 1), (19102, 1), (19103, 1), (19105, 2), (19106, 2), (19109, 3), (19111, 1), (19113, 2), (19117, 1), (19119, 1), (19121, 2), (19126, 1), (19127, 3), (19129, 2), (19135, 1), (19138, 2), (19141, 1), (19142, 3), (19146, 2), (19147, 2), (19149, 1), (19151, 1), (19157, 1), (19158, 1), (19165, 1), (19167, 1), (19169, 2), (19173, 1), (19174, 1), (19177, 2), (19178, 2), (19181, 1), (19182, 1), (19183, 1), (19185, 2), (19187, 2), (19189, 1), (19190, 1), (19191, 1), (19193, 2), (19194, 2), (19195, 2), (19198, 1), (19199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero96F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos96F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck96F

#print axioms MonskyCheck96F.sel_zero96F
#print axioms MonskyCheck96F.sel_pos96F
