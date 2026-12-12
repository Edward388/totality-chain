/-
  bsd/MonskyCheck347F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 69201 ≤ n ≤ 69400, the lists of
  bsd/MonskyCheck347, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero347F   s₂(n) = 0 for every n in zeroList
    sel_pos347F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck347F
open MonskyCheck MonskyFast

def zeroList : List Nat := [69203, 69211, 69217, 69218, 69226, 69234, 69235, 69242, 69243, 69251, 69259, 69265, 69266, 69267, 69289, 69297, 69305, 69306, 69307, 69322, 69323, 69330, 69331, 69339, 69355, 69361, 69369, 69370, 69371, 69378, 69379, 69386, 69387, 69393]
def posList : List (Nat × Nat) := [(69202, 2), (69205, 3), (69206, 1), (69207, 1), (69209, 2), (69213, 1), (69214, 1), (69215, 1), (69221, 1), (69222, 3), (69223, 1), (69227, 2), (69229, 1), (69230, 1), (69231, 1), (69233, 2), (69238, 1), (69239, 1), (69241, 2), (69245, 1), (69247, 1), (69249, 2), (69253, 1), (69254, 1), (69257, 2), (69258, 2), (69261, 1), (69262, 1), (69263, 1), (69269, 1), (69270, 1), (69271, 1), (69274, 2), (69278, 1), (69279, 1), (69281, 2), (69283, 2), (69285, 1), (69287, 3), (69293, 1), (69294, 1), (69295, 1), (69298, 2), (69301, 1), (69302, 1), (69303, 3), (69310, 1), (69311, 1), (69313, 2), (69314, 2), (69315, 2), (69317, 1), (69319, 3), (69321, 2), (69326, 3), (69329, 2), (69334, 1), (69337, 2), (69338, 2), (69341, 1), (69342, 1), (69343, 3), (69346, 2), (69347, 2), (69349, 1), (69351, 1), (69353, 2), (69357, 1), (69358, 1), (69359, 1), (69362, 2), (69365, 1), (69366, 3), (69367, 3), (69373, 3), (69374, 1), (69377, 2), (69382, 3), (69383, 1), (69385, 2), (69389, 1), (69391, 3), (69394, 2), (69395, 2), (69397, 1), (69398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero347F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos347F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck347F

#print axioms MonskyCheck347F.sel_zero347F
#print axioms MonskyCheck347F.sel_pos347F
