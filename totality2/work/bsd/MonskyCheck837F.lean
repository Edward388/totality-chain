/-
  bsd/MonskyCheck837F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 167201 ≤ n ≤ 167400, the lists of
  bsd/MonskyCheck837, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero837F   s₂(n) = 0 for every n in zeroList
    sel_pos837F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck837F
open MonskyCheck MonskyFast

def zeroList : List Nat := [167203, 167219, 167226, 167227, 167233, 167242, 167243, 167257, 167258, 167266, 167267, 167289, 167291, 167298, 167306, 167307, 167313, 167314, 167321, 167322, 167339, 167347, 167361, 167370, 167379, 167386, 167394]
def posList : List (Nat × Nat) := [(167201, 2), (167205, 1), (167206, 1), (167207, 1), (167209, 2), (167210, 2), (167213, 1), (167215, 1), (167217, 2), (167218, 2), (167221, 1), (167223, 1), (167230, 1), (167231, 3), (167234, 2), (167235, 2), (167239, 3), (167241, 2), (167245, 1), (167246, 1), (167249, 2), (167251, 2), (167253, 1), (167254, 3), (167255, 3), (167259, 2), (167261, 1), (167262, 1), (167263, 3), (167269, 1), (167270, 1), (167271, 1), (167273, 2), (167277, 1), (167278, 1), (167279, 1), (167282, 2), (167285, 1), (167287, 1), (167290, 2), (167293, 1), (167294, 3), (167295, 1), (167297, 4), (167299, 2), (167302, 1), (167303, 1), (167305, 2), (167309, 1), (167311, 1), (167315, 2), (167317, 1), (167318, 1), (167323, 2), (167326, 1), (167327, 1), (167329, 2), (167330, 2), (167333, 1), (167338, 2), (167341, 1), (167342, 3), (167345, 2), (167349, 1), (167351, 1), (167353, 2), (167354, 2), (167357, 1), (167358, 1), (167362, 2), (167363, 2), (167365, 1), (167366, 1), (167367, 1), (167369, 2), (167371, 2), (167374, 1), (167377, 2), (167378, 2), (167381, 1), (167383, 1), (167385, 2), (167387, 2), (167389, 1), (167390, 3), (167393, 2), (167395, 2), (167397, 1), (167398, 1), (167399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero837F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos837F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck837F

#print axioms MonskyCheck837F.sel_zero837F
#print axioms MonskyCheck837F.sel_pos837F
