/-
  bsd/MonskyCheck437F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 87201 ≤ n ≤ 87400, the lists of
  bsd/MonskyCheck437, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero437F   s₂(n) = 0 for every n in zeroList
    sel_pos437F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck437F
open MonskyCheck MonskyFast

def zeroList : List Nat := [87202, 87203, 87211, 87226, 87227, 87233, 87235, 87249, 87251, 87259, 87267, 87290, 87297, 87299, 87306, 87307, 87314, 87322, 87323, 87329, 87330, 87338, 87347, 87369, 87370, 87378, 87379, 87386, 87387, 87393, 87394, 87395]
def posList : List (Nat × Nat) := [(87205, 1), (87206, 1), (87207, 1), (87209, 2), (87213, 3), (87214, 1), (87215, 1), (87217, 2), (87218, 2), (87221, 1), (87222, 1), (87223, 1), (87229, 1), (87230, 1), (87231, 1), (87234, 2), (87238, 1), (87239, 1), (87242, 2), (87243, 2), (87245, 3), (87247, 1), (87253, 1), (87254, 1), (87257, 2), (87258, 2), (87261, 1), (87262, 1), (87263, 1), (87265, 2), (87266, 2), (87270, 1), (87271, 1), (87274, 2), (87277, 1), (87279, 1), (87281, 2), (87283, 4), (87286, 3), (87287, 3), (87289, 2), (87293, 1), (87294, 1), (87295, 1), (87298, 2), (87301, 1), (87302, 1), (87303, 1), (87305, 2), (87310, 1), (87311, 1), (87313, 2), (87315, 2), (87317, 1), (87319, 1), (87321, 2), (87326, 3), (87331, 2), (87333, 1), (87334, 1), (87335, 1), (87337, 2), (87339, 2), (87341, 1), (87342, 1), (87343, 1), (87346, 2), (87349, 3), (87351, 1), (87353, 2), (87355, 2), (87357, 1), (87358, 3), (87359, 1), (87361, 2), (87365, 1), (87366, 1), (87371, 2), (87377, 2), (87382, 1), (87383, 1), (87385, 2), (87389, 1), (87391, 1), (87397, 3), (87398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero437F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos437F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck437F

#print axioms MonskyCheck437F.sel_zero437F
#print axioms MonskyCheck437F.sel_pos437F
