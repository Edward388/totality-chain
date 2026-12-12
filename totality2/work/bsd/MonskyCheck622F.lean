/-
  bsd/MonskyCheck622F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 124201 ≤ n ≤ 124400, the lists of
  bsd/MonskyCheck622, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero622F   s₂(n) = 0 for every n in zeroList
    sel_pos622F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck622F
open MonskyCheck MonskyFast

def zeroList : List Nat := [124201, 124203, 124210, 124211, 124219, 124226, 124233, 124234, 124235, 124242, 124251, 124257, 124259, 124266, 124282, 124283, 124289, 124291, 124305, 124306, 124314, 124322, 124323, 124329, 124330, 124338, 124339, 124363, 124370, 124377, 124378, 124379, 124386, 124387, 124393, 124395]
def posList : List (Nat × Nat) := [(124202, 2), (124205, 3), (124206, 1), (124207, 1), (124213, 1), (124214, 1), (124217, 2), (124221, 1), (124222, 1), (124223, 1), (124229, 1), (124230, 1), (124231, 1), (124237, 1), (124238, 1), (124239, 1), (124241, 2), (124243, 2), (124246, 3), (124247, 1), (124249, 2), (124253, 3), (124255, 1), (124258, 2), (124261, 1), (124262, 1), (124265, 2), (124269, 1), (124271, 1), (124273, 2), (124274, 2), (124277, 1), (124278, 1), (124279, 1), (124285, 1), (124286, 1), (124287, 1), (124293, 1), (124294, 1), (124295, 1), (124297, 2), (124298, 2), (124301, 1), (124302, 1), (124303, 1), (124307, 2), (124309, 1), (124310, 1), (124311, 1), (124318, 1), (124319, 1), (124321, 2), (124327, 3), (124331, 2), (124333, 1), (124334, 1), (124337, 2), (124341, 1), (124342, 1), (124343, 1), (124345, 2), (124346, 2), (124347, 2), (124349, 1), (124351, 1), (124354, 2), (124355, 2), (124357, 1), (124358, 1), (124359, 1), (124361, 2), (124365, 1), (124366, 1), (124367, 1), (124369, 2), (124373, 1), (124374, 1), (124381, 1), (124382, 1), (124383, 1), (124385, 2), (124390, 1), (124391, 1), (124397, 1), (124399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero622F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos622F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck622F

#print axioms MonskyCheck622F.sel_zero622F
#print axioms MonskyCheck622F.sel_pos622F
