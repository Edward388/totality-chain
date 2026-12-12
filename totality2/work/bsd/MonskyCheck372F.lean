/-
  bsd/MonskyCheck372F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 74201 ≤ n ≤ 74400, the lists of
  bsd/MonskyCheck372, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero372F   s₂(n) = 0 for every n in zeroList
    sel_pos372F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck372F
open MonskyCheck MonskyFast

def zeroList : List Nat := [74202, 74203, 74210, 74211, 74217, 74219, 74226, 74227, 74233, 74234, 74251, 74258, 74266, 74274, 74281, 74289, 74290, 74298, 74299, 74306, 74307, 74323, 74330, 74337, 74338, 74346, 74347, 74355, 74361, 74362, 74363, 74370, 74371, 74378, 74386, 74393]
def posList : List (Nat × Nat) := [(74201, 2), (74206, 1), (74207, 1), (74209, 2), (74213, 1), (74215, 1), (74218, 2), (74221, 1), (74222, 1), (74229, 1), (74230, 1), (74231, 1), (74237, 3), (74238, 1), (74239, 1), (74242, 2), (74243, 2), (74245, 3), (74246, 1), (74247, 1), (74249, 2), (74253, 1), (74254, 1), (74255, 1), (74257, 2), (74261, 1), (74262, 1), (74265, 2), (74267, 2), (74269, 3), (74270, 1), (74271, 1), (74278, 1), (74279, 1), (74282, 2), (74283, 2), (74285, 1), (74287, 1), (74291, 2), (74293, 1), (74297, 2), (74301, 1), (74302, 1), (74303, 1), (74305, 2), (74309, 1), (74310, 1), (74311, 1), (74314, 2), (74315, 2), (74317, 1), (74318, 1), (74319, 1), (74321, 2), (74326, 1), (74327, 1), (74329, 2), (74334, 1), (74335, 1), (74339, 2), (74341, 3), (74342, 1), (74343, 1), (74345, 2), (74351, 1), (74353, 2), (74354, 2), (74357, 1), (74359, 1), (74365, 1), (74369, 2), (74373, 1), (74374, 3), (74377, 2), (74379, 2), (74381, 1), (74383, 1), (74387, 2), (74389, 1), (74390, 1), (74391, 1), (74395, 2), (74397, 1), (74398, 1), (74399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero372F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos372F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck372F

#print axioms MonskyCheck372F.sel_zero372F
#print axioms MonskyCheck372F.sel_pos372F
