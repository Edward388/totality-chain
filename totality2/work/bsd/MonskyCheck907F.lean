/-
  bsd/MonskyCheck907F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 181201 ≤ n ≤ 181400, the lists of
  bsd/MonskyCheck907, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero907F   s₂(n) = 0 for every n in zeroList
    sel_pos907F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck907F
open MonskyCheck MonskyFast

def zeroList : List Nat := [181209, 181211, 181218, 181219, 181235, 181241, 181243, 181249, 181257, 181259, 181265, 181266, 181274, 181281, 181283, 181290, 181298, 181306, 181315, 181322, 181329, 181330, 181331, 181338, 181346, 181347, 181354, 181355, 181363, 181369, 181370, 181387, 181393]
def posList : List (Nat × Nat) := [(181201, 2), (181205, 3), (181207, 1), (181210, 2), (181213, 1), (181214, 1), (181217, 2), (181221, 1), (181223, 1), (181226, 2), (181227, 2), (181229, 1), (181230, 1), (181231, 1), (181234, 2), (181237, 1), (181238, 1), (181239, 1), (181245, 1), (181246, 1), (181247, 1), (181253, 1), (181254, 3), (181255, 1), (181261, 1), (181262, 1), (181263, 1), (181267, 2), (181270, 1), (181271, 3), (181273, 2), (181277, 1), (181279, 1), (181282, 2), (181285, 1), (181286, 1), (181289, 2), (181291, 2), (181293, 1), (181294, 1), (181295, 3), (181297, 2), (181299, 2), (181301, 1), (181302, 1), (181303, 1), (181307, 2), (181309, 1), (181310, 1), (181311, 1), (181313, 2), (181317, 1), (181318, 1), (181319, 1), (181321, 2), (181326, 1), (181327, 1), (181333, 3), (181334, 1), (181335, 1), (181339, 2), (181342, 1), (181343, 3), (181345, 2), (181351, 3), (181353, 2), (181357, 1), (181358, 1), (181361, 2), (181362, 2), (181365, 1), (181366, 1), (181367, 1), (181371, 2), (181373, 1), (181374, 1), (181378, 2), (181381, 1), (181382, 3), (181383, 1), (181385, 2), (181389, 1), (181390, 1), (181391, 1), (181394, 2), (181397, 1), (181399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero907F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos907F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck907F

#print axioms MonskyCheck907F.sel_zero907F
#print axioms MonskyCheck907F.sel_pos907F
