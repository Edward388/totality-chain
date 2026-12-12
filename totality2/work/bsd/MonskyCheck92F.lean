/-
  bsd/MonskyCheck92F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 18201 ≤ n ≤ 18400, the lists of
  bsd/MonskyCheck92, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero92F   s₂(n) = 0 for every n in zeroList
    sel_pos92F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck92F
open MonskyCheck MonskyFast

def zeroList : List Nat := [18201, 18202, 18203, 18209, 18211, 18218, 18226, 18227, 18235, 18251, 18258, 18266, 18267, 18273, 18282, 18283, 18291, 18298, 18305, 18307, 18314, 18321, 18331, 18337, 18338, 18339, 18345, 18346, 18347, 18361, 18362, 18370, 18371, 18379, 18386, 18393, 18394, 18395]
def posList : List (Nat × Nat) := [(18205, 1), (18206, 1), (18210, 2), (18213, 1), (18214, 1), (18215, 1), (18217, 2), (18219, 2), (18221, 3), (18222, 1), (18223, 1), (18229, 1), (18230, 1), (18231, 1), (18233, 2), (18237, 1), (18238, 1), (18239, 1), (18241, 2), (18242, 2), (18245, 3), (18246, 1), (18247, 1), (18249, 2), (18253, 1), (18254, 1), (18255, 1), (18257, 2), (18262, 1), (18263, 1), (18265, 2), (18269, 1), (18274, 2), (18278, 1), (18281, 2), (18285, 1), (18286, 3), (18287, 1), (18289, 2), (18290, 2), (18293, 1), (18294, 3), (18295, 1), (18299, 2), (18301, 1), (18302, 1), (18303, 1), (18309, 1), (18310, 1), (18311, 1), (18313, 2), (18317, 1), (18318, 1), (18319, 1), (18322, 2), (18323, 2), (18327, 1), (18329, 2), (18330, 2), (18334, 1), (18335, 1), (18341, 1), (18343, 3), (18349, 1), (18353, 2), (18354, 2), (18355, 2), (18357, 1), (18358, 1), (18359, 1), (18363, 2), (18365, 1), (18366, 1), (18367, 1), (18373, 1), (18374, 1), (18377, 2), (18381, 1), (18382, 1), (18383, 3), (18385, 2), (18389, 3), (18390, 1), (18391, 1), (18397, 1), (18398, 1), (18399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero92F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos92F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck92F

#print axioms MonskyCheck92F.sel_zero92F
#print axioms MonskyCheck92F.sel_pos92F
