/-
  bsd/MonskyCheck937F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 187201 ≤ n ≤ 187400, the lists of
  bsd/MonskyCheck937, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero937F   s₂(n) = 0 for every n in zeroList
    sel_pos937F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck937F
open MonskyCheck MonskyFast

def zeroList : List Nat := [187210, 187211, 187219, 187226, 187234, 187235, 187242, 187251, 187257, 187258, 187267, 187274, 187282, 187283, 187297, 187305, 187306, 187314, 187315, 187321, 187330, 187339, 187346, 187347, 187354, 187370, 187377, 187378, 187379, 187385, 187386, 187387, 187394]
def posList : List (Nat × Nat) := [(187201, 2), (187202, 2), (187203, 2), (187205, 3), (187206, 1), (187207, 1), (187213, 3), (187214, 1), (187215, 1), (187217, 2), (187221, 1), (187222, 1), (187223, 1), (187231, 1), (187233, 2), (187237, 1), (187238, 3), (187239, 3), (187241, 2), (187243, 2), (187246, 1), (187247, 3), (187249, 2), (187253, 1), (187255, 1), (187259, 2), (187261, 1), (187262, 1), (187265, 2), (187269, 1), (187270, 1), (187271, 1), (187273, 2), (187277, 1), (187279, 1), (187285, 1), (187286, 1), (187287, 1), (187289, 2), (187291, 2), (187293, 1), (187294, 1), (187295, 1), (187298, 2), (187301, 1), (187302, 1), (187303, 1), (187307, 2), (187309, 1), (187310, 1), (187311, 1), (187313, 2), (187318, 1), (187319, 1), (187322, 2), (187323, 2), (187329, 2), (187331, 2), (187333, 1), (187334, 1), (187337, 2), (187338, 2), (187341, 1), (187342, 1), (187343, 1), (187345, 2), (187349, 1), (187351, 1), (187355, 2), (187357, 1), (187358, 3), (187361, 2), (187363, 2), (187365, 1), (187366, 1), (187367, 1), (187369, 2), (187373, 1), (187374, 1), (187381, 1), (187382, 1), (187383, 1), (187390, 1), (187391, 1), (187393, 2), (187397, 1), (187399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero937F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos937F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck937F

#print axioms MonskyCheck937F.sel_zero937F
#print axioms MonskyCheck937F.sel_pos937F
