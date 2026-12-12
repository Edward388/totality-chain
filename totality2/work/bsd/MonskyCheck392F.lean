/-
  bsd/MonskyCheck392F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 78201 ≤ n ≤ 78400, the lists of
  bsd/MonskyCheck392, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero392F   s₂(n) = 0 for every n in zeroList
    sel_pos392F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck392F
open MonskyCheck MonskyFast

def zeroList : List Nat := [78202, 78203, 78217, 78227, 78234, 78235, 78249, 78257, 78258, 78259, 78265, 78266, 78283, 78290, 78297, 78299, 78306, 78307, 78314, 78315, 78321, 78323, 78330, 78347, 78362, 78370, 78371, 78378, 78386, 78387, 78394]
def posList : List (Nat × Nat) := [(78205, 3), (78206, 1), (78207, 1), (78209, 2), (78211, 2), (78214, 1), (78215, 1), (78218, 2), (78221, 1), (78222, 1), (78223, 1), (78226, 2), (78229, 1), (78230, 1), (78231, 1), (78233, 2), (78238, 1), (78239, 1), (78241, 2), (78242, 2), (78243, 2), (78245, 3), (78251, 2), (78254, 1), (78261, 1), (78262, 1), (78263, 1), (78267, 2), (78269, 3), (78270, 1), (78271, 1), (78274, 2), (78277, 1), (78278, 1), (78279, 3), (78281, 2), (78285, 1), (78286, 1), (78289, 2), (78293, 1), (78294, 1), (78295, 1), (78298, 2), (78301, 1), (78303, 1), (78305, 2), (78310, 1), (78311, 1), (78313, 2), (78317, 1), (78322, 2), (78326, 1), (78329, 2), (78331, 2), (78333, 1), (78334, 1), (78335, 1), (78338, 2), (78339, 2), (78341, 1), (78342, 1), (78343, 1), (78346, 2), (78349, 1), (78353, 2), (78355, 2), (78357, 1), (78358, 1), (78359, 1), (78361, 2), (78365, 1), (78366, 1), (78367, 1), (78369, 2), (78373, 1), (78374, 1), (78377, 2), (78379, 2), (78382, 1), (78383, 1), (78385, 2), (78389, 1), (78391, 1), (78393, 2), (78395, 2), (78397, 1), (78398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero392F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos392F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck392F

#print axioms MonskyCheck392F.sel_zero392F
#print axioms MonskyCheck392F.sel_pos392F
