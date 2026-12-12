/-
  bsd/MonskyCheck352F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 70201 ≤ n ≤ 70400, the lists of
  bsd/MonskyCheck352, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero352F   s₂(n) = 0 for every n in zeroList
    sel_pos352F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck352F
open MonskyCheck MonskyFast

def zeroList : List Nat := [70202, 70210, 70211, 70219, 70226, 70234, 70251, 70259, 70265, 70282, 70283, 70298, 70314, 70329, 70331, 70338, 70339, 70346, 70347, 70354, 70377, 70379, 70385, 70386, 70387, 70394]
def posList : List (Nat × Nat) := [(70201, 2), (70203, 2), (70205, 1), (70206, 1), (70207, 1), (70213, 1), (70214, 1), (70215, 3), (70221, 1), (70222, 1), (70223, 1), (70229, 1), (70230, 1), (70231, 3), (70233, 2), (70235, 2), (70237, 1), (70238, 1), (70239, 1), (70241, 2), (70242, 2), (70243, 2), (70246, 1), (70247, 1), (70249, 2), (70253, 1), (70255, 1), (70257, 2), (70258, 2), (70261, 3), (70267, 2), (70269, 1), (70270, 1), (70271, 1), (70273, 2), (70274, 4), (70277, 1), (70278, 1), (70279, 1), (70285, 1), (70286, 3), (70287, 1), (70289, 2), (70291, 2), (70293, 1), (70294, 1), (70295, 1), (70297, 2), (70302, 1), (70303, 1), (70305, 2), (70306, 2), (70307, 2), (70309, 1), (70310, 3), (70311, 1), (70313, 2), (70318, 1), (70319, 1), (70321, 2), (70322, 2), (70323, 2), (70327, 1), (70330, 2), (70333, 1), (70334, 1), (70337, 2), (70341, 1), (70342, 1), (70343, 1), (70345, 2), (70349, 1), (70351, 1), (70355, 2), (70358, 1), (70359, 1), (70361, 2), (70363, 2), (70365, 1), (70366, 1), (70367, 1), (70369, 2), (70370, 2), (70373, 1), (70374, 1), (70378, 2), (70381, 1), (70382, 1), (70383, 1), (70390, 1), (70391, 1), (70393, 2), (70397, 1), (70399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero352F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos352F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck352F

#print axioms MonskyCheck352F.sel_zero352F
#print axioms MonskyCheck352F.sel_pos352F
