/-
  bsd/MonskyCheck442F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 88201 ≤ n ≤ 88400, the lists of
  bsd/MonskyCheck442, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero442F   s₂(n) = 0 for every n in zeroList
    sel_pos442F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck442F
open MonskyCheck MonskyFast

def zeroList : List Nat := [88202, 88210, 88211, 88217, 88219, 88233, 88251, 88257, 88259, 88265, 88267, 88274, 88283, 88291, 88306, 88307, 88322, 88323, 88329, 88331, 88338, 88339, 88361, 88363, 88369, 88370, 88377, 88378, 88379, 88385, 88386]
def posList : List (Nat × Nat) := [(88201, 2), (88203, 2), (88205, 1), (88206, 3), (88207, 3), (88213, 3), (88214, 1), (88215, 3), (88221, 3), (88222, 1), (88223, 1), (88226, 2), (88229, 1), (88230, 1), (88231, 1), (88234, 2), (88235, 2), (88237, 1), (88238, 1), (88239, 1), (88241, 2), (88242, 2), (88243, 2), (88246, 1), (88247, 1), (88253, 1), (88255, 3), (88258, 2), (88261, 1), (88262, 1), (88266, 2), (88269, 1), (88270, 1), (88271, 3), (88273, 4), (88277, 1), (88278, 3), (88279, 1), (88282, 2), (88285, 1), (88286, 1), (88287, 1), (88289, 2), (88293, 1), (88294, 3), (88295, 1), (88297, 2), (88301, 1), (88302, 1), (88303, 1), (88309, 1), (88310, 1), (88311, 1), (88313, 2), (88314, 2), (88315, 2), (88318, 1), (88319, 1), (88321, 2), (88327, 1), (88333, 1), (88334, 1), (88337, 2), (88341, 1), (88342, 1), (88345, 2), (88346, 2), (88349, 1), (88351, 1), (88354, 2), (88355, 4), (88357, 1), (88358, 1), (88359, 1), (88365, 1), (88366, 1), (88367, 1), (88373, 1), (88374, 1), (88381, 1), (88382, 1), (88383, 1), (88390, 1), (88391, 1), (88393, 2), (88394, 2), (88395, 2), (88397, 1), (88399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero442F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos442F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck442F

#print axioms MonskyCheck442F.sel_zero442F
#print axioms MonskyCheck442F.sel_pos442F
