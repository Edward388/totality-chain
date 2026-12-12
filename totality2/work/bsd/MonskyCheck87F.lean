/-
  bsd/MonskyCheck87F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 17201 ≤ n ≤ 17400, the lists of
  bsd/MonskyCheck87, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero87F   s₂(n) = 0 for every n in zeroList
    sel_pos87F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck87F
open MonskyCheck MonskyFast

def zeroList : List Nat := [17203, 17233, 17258, 17267, 17281, 17291, 17299, 17314, 17315, 17322, 17329, 17330, 17331, 17337, 17338, 17339, 17347, 17354, 17363, 17369, 17371, 17386, 17387]
def posList : List (Nat × Nat) := [(17201, 2), (17202, 2), (17205, 1), (17206, 1), (17207, 1), (17209, 2), (17210, 2), (17211, 2), (17213, 1), (17214, 1), (17215, 1), (17218, 2), (17219, 2), (17221, 1), (17222, 1), (17223, 1), (17227, 2), (17229, 1), (17230, 1), (17231, 1), (17234, 2), (17237, 1), (17239, 1), (17241, 2), (17242, 2), (17243, 2), (17245, 3), (17246, 1), (17247, 1), (17249, 2), (17251, 2), (17254, 1), (17255, 1), (17257, 2), (17259, 2), (17261, 1), (17263, 1), (17265, 2), (17266, 4), (17269, 1), (17270, 1), (17273, 2), (17274, 2), (17277, 1), (17278, 1), (17279, 1), (17282, 2), (17283, 2), (17285, 1), (17286, 1), (17287, 1), (17290, 2), (17293, 1), (17294, 1), (17295, 1), (17301, 3), (17302, 1), (17305, 2), (17306, 2), (17309, 1), (17310, 1), (17311, 3), (17313, 2), (17317, 1), (17318, 1), (17319, 1), (17321, 2), (17323, 2), (17326, 1), (17327, 1), (17333, 1), (17335, 1), (17341, 1), (17342, 1), (17345, 2), (17349, 1), (17351, 1), (17353, 2), (17355, 2), (17357, 3), (17358, 1), (17359, 1), (17362, 2), (17365, 1), (17366, 3), (17367, 1), (17373, 1), (17374, 1), (17377, 2), (17378, 2), (17381, 1), (17382, 1), (17383, 1), (17385, 2), (17389, 1), (17390, 1), (17391, 1), (17393, 2), (17394, 2), (17398, 1), (17399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero87F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos87F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck87F

#print axioms MonskyCheck87F.sel_zero87F
#print axioms MonskyCheck87F.sel_pos87F
