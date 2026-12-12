/-
  bsd/MonskyCheck142F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 28201 ≤ n ≤ 28400, the lists of
  bsd/MonskyCheck142, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero142F   s₂(n) = 0 for every n in zeroList
    sel_pos142F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck142F
open MonskyCheck MonskyFast

def zeroList : List Nat := [28202, 28209, 28210, 28211, 28219, 28226, 28235, 28257, 28259, 28267, 28274, 28283, 28290, 28298, 28307, 28330, 28331, 28337, 28338, 28346, 28347, 28355, 28362, 28369, 28370, 28379, 28385, 28387, 28394]
def posList : List (Nat × Nat) := [(28201, 2), (28203, 2), (28205, 3), (28207, 1), (28213, 3), (28214, 1), (28217, 2), (28218, 2), (28221, 3), (28222, 3), (28229, 1), (28230, 1), (28231, 3), (28234, 2), (28237, 1), (28238, 3), (28239, 1), (28241, 2), (28243, 2), (28245, 1), (28246, 1), (28247, 3), (28249, 2), (28253, 1), (28254, 1), (28255, 1), (28258, 2), (28261, 1), (28262, 1), (28263, 1), (28265, 2), (28266, 2), (28270, 1), (28271, 1), (28277, 1), (28279, 1), (28281, 2), (28282, 2), (28285, 1), (28286, 1), (28289, 2), (28291, 2), (28293, 1), (28294, 1), (28295, 1), (28297, 2), (28299, 2), (28301, 1), (28302, 1), (28303, 1), (28306, 2), (28309, 1), (28310, 1), (28311, 1), (28313, 2), (28315, 2), (28317, 1), (28318, 1), (28319, 1), (28321, 2), (28326, 1), (28327, 1), (28329, 2), (28333, 3), (28334, 1), (28335, 1), (28339, 2), (28342, 1), (28343, 1), (28345, 2), (28349, 1), (28351, 1), (28353, 2), (28354, 2), (28357, 1), (28358, 1), (28361, 2), (28363, 2), (28365, 1), (28366, 1), (28367, 1), (28373, 1), (28374, 3), (28378, 2), (28381, 3), (28382, 1), (28383, 1), (28389, 1), (28390, 1), (28391, 1), (28393, 2), (28397, 3), (28398, 1), (28399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero142F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos142F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck142F

#print axioms MonskyCheck142F.sel_zero142F
#print axioms MonskyCheck142F.sel_pos142F
