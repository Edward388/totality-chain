/-
  bsd/MonskyCheck366F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 73001 ≤ n ≤ 73200, the lists of
  bsd/MonskyCheck366, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero366F   s₂(n) = 0 for every n in zeroList
    sel_pos366F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck366F
open MonskyCheck MonskyFast

def zeroList : List Nat := [73003, 73019, 73041, 73042, 73043, 73051, 73057, 73066, 73081, 73082, 73083, 73090, 73091, 73097, 73099, 73106, 73113, 73114, 73115, 73131, 73137, 73139, 73155, 73163, 73169, 73178, 73185, 73187]
def posList : List (Nat × Nat) := [(73001, 2), (73005, 1), (73006, 1), (73007, 1), (73009, 2), (73011, 2), (73013, 1), (73014, 1), (73015, 1), (73018, 2), (73021, 1), (73022, 1), (73023, 1), (73027, 2), (73029, 1), (73030, 1), (73031, 1), (73033, 2), (73037, 1), (73038, 1), (73039, 1), (73045, 1), (73046, 1), (73047, 3), (73049, 4), (73054, 1), (73055, 3), (73058, 2), (73061, 1), (73063, 1), (73065, 2), (73067, 2), (73069, 3), (73070, 1), (73073, 2), (73074, 2), (73077, 1), (73078, 1), (73079, 1), (73085, 1), (73086, 3), (73087, 3), (73093, 1), (73094, 1), (73095, 1), (73102, 1), (73103, 3), (73105, 2), (73109, 1), (73110, 1), (73111, 3), (73118, 1), (73119, 1), (73121, 2), (73122, 2), (73123, 2), (73126, 1), (73127, 1), (73129, 2), (73130, 2), (73133, 1), (73135, 1), (73138, 2), (73141, 1), (73142, 1), (73145, 2), (73146, 2), (73147, 2), (73149, 1), (73151, 3), (73153, 2), (73154, 2), (73158, 1), (73159, 1), (73162, 2), (73165, 1), (73166, 1), (73171, 2), (73173, 1), (73174, 1), (73181, 1), (73182, 1), (73183, 1), (73186, 2), (73189, 1), (73190, 1), (73191, 1), (73193, 2), (73194, 2), (73195, 2), (73198, 1), (73199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero366F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos366F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck366F

#print axioms MonskyCheck366F.sel_zero366F
#print axioms MonskyCheck366F.sel_pos366F
