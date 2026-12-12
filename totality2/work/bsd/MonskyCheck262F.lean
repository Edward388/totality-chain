/-
  bsd/MonskyCheck262F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 52201 ≤ n ≤ 52400, the lists of
  bsd/MonskyCheck262, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero262F   s₂(n) = 0 for every n in zeroList
    sel_pos262F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck262F
open MonskyCheck MonskyFast

def zeroList : List Nat := [52219, 52233, 52235, 52242, 52251, 52257, 52258, 52259, 52266, 52267, 52274, 52282, 52291, 52298, 52305, 52314, 52315, 52323, 52329, 52330, 52355, 52363, 52370, 52378, 52379, 52386, 52387, 52394, 52395]
def posList : List (Nat × Nat) := [(52201, 2), (52202, 2), (52203, 2), (52205, 1), (52206, 1), (52207, 1), (52210, 2), (52211, 2), (52213, 1), (52214, 1), (52217, 2), (52222, 1), (52223, 1), (52226, 2), (52229, 1), (52230, 1), (52231, 1), (52237, 1), (52238, 1), (52239, 1), (52241, 2), (52243, 2), (52246, 1), (52247, 1), (52249, 2), (52253, 1), (52255, 1), (52261, 1), (52262, 1), (52265, 2), (52269, 3), (52270, 1), (52271, 1), (52273, 2), (52277, 3), (52278, 3), (52279, 1), (52285, 1), (52286, 1), (52287, 1), (52289, 2), (52293, 1), (52294, 3), (52295, 1), (52297, 2), (52301, 1), (52302, 1), (52303, 1), (52306, 2), (52307, 2), (52310, 1), (52311, 3), (52313, 2), (52318, 1), (52319, 3), (52321, 2), (52322, 2), (52327, 1), (52331, 2), (52333, 1), (52334, 1), (52337, 2), (52338, 2), (52339, 2), (52341, 1), (52342, 1), (52343, 3), (52346, 2), (52347, 2), (52349, 1), (52351, 1), (52354, 2), (52357, 1), (52358, 1), (52359, 1), (52361, 2), (52365, 1), (52366, 1), (52367, 1), (52369, 2), (52373, 1), (52374, 1), (52377, 2), (52382, 1), (52383, 1), (52385, 2), (52391, 1), (52397, 1), (52399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero262F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos262F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck262F

#print axioms MonskyCheck262F.sel_zero262F
#print axioms MonskyCheck262F.sel_pos262F
