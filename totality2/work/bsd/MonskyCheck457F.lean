/-
  bsd/MonskyCheck457F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 91201 ≤ n ≤ 91400, the lists of
  bsd/MonskyCheck457, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero457F   s₂(n) = 0 for every n in zeroList
    sel_pos457F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck457F
open MonskyCheck MonskyFast

def zeroList : List Nat := [91201, 91203, 91209, 91211, 91217, 91218, 91219, 91226, 91235, 91243, 91257, 91258, 91259, 91266, 91273, 91274, 91281, 91283, 91289, 91290, 91291, 91307, 91315, 91321, 91322, 91330, 91331, 91338, 91339, 91347, 91354, 91362, 91370, 91371, 91378, 91379, 91387]
def posList : List (Nat × Nat) := [(91202, 2), (91205, 3), (91207, 1), (91210, 2), (91213, 3), (91214, 1), (91221, 1), (91222, 1), (91223, 1), (91227, 2), (91229, 1), (91230, 1), (91231, 1), (91237, 1), (91239, 1), (91241, 2), (91245, 1), (91246, 1), (91247, 1), (91249, 2), (91253, 1), (91254, 3), (91255, 1), (91261, 1), (91262, 1), (91263, 1), (91265, 2), (91267, 2), (91270, 1), (91271, 1), (91277, 1), (91279, 1), (91282, 2), (91285, 1), (91286, 1), (91293, 1), (91294, 3), (91297, 2), (91298, 2), (91299, 2), (91301, 1), (91302, 3), (91303, 1), (91306, 2), (91309, 1), (91310, 1), (91311, 1), (91313, 2), (91317, 1), (91318, 1), (91319, 1), (91326, 1), (91327, 1), (91329, 2), (91334, 1), (91335, 1), (91337, 2), (91342, 1), (91343, 3), (91345, 2), (91346, 2), (91349, 1), (91351, 1), (91353, 2), (91357, 3), (91358, 3), (91361, 2), (91363, 2), (91365, 1), (91366, 1), (91367, 1), (91369, 2), (91373, 1), (91374, 1), (91381, 1), (91382, 1), (91383, 1), (91389, 1), (91390, 1), (91391, 1), (91393, 2), (91394, 2), (91397, 1), (91398, 1), (91399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero457F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos457F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck457F

#print axioms MonskyCheck457F.sel_zero457F
#print axioms MonskyCheck457F.sel_pos457F
