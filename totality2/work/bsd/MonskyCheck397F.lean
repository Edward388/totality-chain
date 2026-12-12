/-
  bsd/MonskyCheck397F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 79201 ≤ n ≤ 79400, the lists of
  bsd/MonskyCheck397, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero397F   s₂(n) = 0 for every n in zeroList
    sel_pos397F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck397F
open MonskyCheck MonskyFast

def zeroList : List Nat := [79203, 79219, 79226, 79234, 79235, 79242, 79249, 79251, 79257, 79258, 79259, 79266, 79267, 79274, 79283, 79297, 79305, 79306, 79307, 79314, 79321, 79330, 79338, 79345, 79369, 79370, 79377, 79378, 79379, 79395]
def posList : List (Nat × Nat) := [(79201, 2), (79205, 1), (79206, 1), (79207, 1), (79211, 2), (79213, 1), (79214, 1), (79215, 3), (79217, 2), (79221, 1), (79222, 1), (79223, 1), (79229, 1), (79230, 1), (79231, 1), (79237, 1), (79238, 1), (79239, 1), (79241, 2), (79243, 2), (79246, 1), (79247, 3), (79253, 1), (79262, 1), (79265, 2), (79269, 1), (79270, 1), (79271, 1), (79273, 2), (79277, 1), (79278, 3), (79279, 1), (79285, 3), (79286, 1), (79287, 1), (79289, 2), (79291, 2), (79293, 1), (79294, 1), (79295, 1), (79298, 2), (79301, 1), (79302, 1), (79303, 1), (79309, 1), (79310, 1), (79311, 1), (79313, 2), (79315, 2), (79318, 1), (79319, 1), (79322, 2), (79323, 2), (79327, 1), (79329, 2), (79333, 1), (79334, 1), (79337, 2), (79339, 2), (79341, 1), (79342, 1), (79343, 1), (79346, 2), (79347, 2), (79349, 1), (79351, 3), (79354, 2), (79355, 2), (79357, 1), (79358, 1), (79359, 1), (79361, 2), (79363, 2), (79365, 1), (79366, 1), (79367, 1), (79373, 1), (79374, 1), (79381, 1), (79382, 1), (79383, 1), (79385, 2), (79386, 2), (79387, 2), (79390, 1), (79391, 1), (79393, 2), (79394, 2), (79397, 1), (79399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero397F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos397F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck397F

#print axioms MonskyCheck397F.sel_zero397F
#print axioms MonskyCheck397F.sel_pos397F
