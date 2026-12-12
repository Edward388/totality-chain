/-
  bsd/MonskyCheck57F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 11201 ≤ n ≤ 11400, the lists of
  bsd/MonskyCheck57, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero57F   s₂(n) = 0 for every n in zeroList
    sel_pos57F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck57F
open MonskyCheck MonskyFast

def zeroList : List Nat := [11202, 11209, 11210, 11217, 11219, 11227, 11242, 11243, 11251, 11266, 11274, 11283, 11289, 11291, 11299, 11305, 11306, 11315, 11337, 11338, 11339, 11354, 11355, 11362, 11363, 11370, 11371, 11386, 11395]
def posList : List (Nat × Nat) := [(11201, 2), (11203, 2), (11206, 1), (11207, 1), (11211, 2), (11213, 1), (11215, 1), (11218, 2), (11222, 1), (11226, 2), (11229, 1), (11230, 1), (11231, 1), (11233, 2), (11234, 2), (11235, 2), (11237, 3), (11238, 3), (11239, 1), (11245, 1), (11246, 1), (11247, 1), (11249, 2), (11254, 3), (11255, 1), (11257, 2), (11258, 2), (11261, 1), (11262, 1), (11263, 1), (11265, 2), (11267, 2), (11269, 1), (11273, 2), (11278, 1), (11279, 1), (11281, 2), (11282, 2), (11285, 1), (11287, 1), (11290, 2), (11293, 1), (11294, 1), (11297, 2), (11298, 2), (11301, 1), (11302, 1), (11303, 1), (11307, 2), (11309, 1), (11310, 1), (11311, 1), (11314, 2), (11317, 1), (11318, 1), (11321, 2), (11326, 3), (11327, 3), (11329, 2), (11330, 2), (11333, 1), (11334, 1), (11335, 1), (11341, 1), (11342, 1), (11343, 1), (11345, 2), (11346, 2), (11347, 2), (11351, 1), (11353, 2), (11357, 3), (11359, 1), (11361, 2), (11365, 1), (11366, 1), (11369, 2), (11373, 1), (11377, 2), (11378, 2), (11379, 2), (11381, 1), (11382, 1), (11383, 1), (11387, 2), (11389, 1), (11390, 1), (11391, 1), (11393, 2), (11397, 1), (11398, 3), (11399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero57F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos57F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck57F

#print axioms MonskyCheck57F.sel_zero57F
#print axioms MonskyCheck57F.sel_pos57F
