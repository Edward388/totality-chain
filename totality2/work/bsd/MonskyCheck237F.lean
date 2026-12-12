/-
  bsd/MonskyCheck237F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 47201 ≤ n ≤ 47400, the lists of
  bsd/MonskyCheck237, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero237F   s₂(n) = 0 for every n in zeroList
    sel_pos237F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck237F
open MonskyCheck MonskyFast

def zeroList : List Nat := [47202, 47211, 47217, 47226, 47227, 47234, 47243, 47251, 47257, 47258, 47267, 47274, 47283, 47289, 47298, 47315, 47330, 47337, 47338, 47339, 47346, 47347, 47354, 47361, 47363, 47369, 47370, 47371, 47379, 47386, 47387, 47393]
def posList : List (Nat × Nat) := [(47201, 2), (47203, 2), (47206, 1), (47207, 1), (47209, 2), (47210, 2), (47213, 1), (47215, 1), (47218, 2), (47219, 2), (47221, 1), (47222, 1), (47229, 1), (47230, 1), (47231, 1), (47233, 2), (47235, 2), (47237, 1), (47238, 3), (47239, 3), (47242, 2), (47245, 1), (47246, 1), (47247, 1), (47249, 2), (47253, 1), (47254, 1), (47255, 1), (47261, 1), (47262, 1), (47263, 3), (47265, 2), (47266, 2), (47269, 1), (47270, 1), (47271, 1), (47273, 4), (47278, 1), (47279, 1), (47281, 2), (47282, 2), (47287, 1), (47290, 2), (47293, 1), (47294, 1), (47297, 2), (47299, 4), (47301, 1), (47302, 1), (47303, 1), (47305, 2), (47306, 2), (47307, 2), (47309, 1), (47310, 1), (47314, 2), (47317, 1), (47318, 1), (47319, 1), (47321, 2), (47323, 2), (47326, 1), (47327, 1), (47329, 2), (47333, 1), (47335, 1), (47341, 1), (47342, 1), (47343, 1), (47345, 2), (47351, 1), (47353, 2), (47355, 2), (47357, 3), (47359, 1), (47362, 2), (47365, 1), (47366, 1), (47373, 1), (47374, 1), (47377, 2), (47378, 2), (47381, 1), (47382, 1), (47389, 1), (47390, 1), (47391, 1), (47395, 2), (47397, 1), (47398, 1), (47399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero237F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos237F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck237F

#print axioms MonskyCheck237F.sel_zero237F
#print axioms MonskyCheck237F.sel_pos237F
