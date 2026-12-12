/-
  bsd/MonskyCheck267F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 53201 ≤ n ≤ 53400, the lists of
  bsd/MonskyCheck267, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero267F   s₂(n) = 0 for every n in zeroList
    sel_pos267F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck267F
open MonskyCheck MonskyFast

def zeroList : List Nat := [53202, 53203, 53210, 53218, 53219, 53234, 53241, 53257, 53258, 53267, 53274, 53299, 53305, 53306, 53313, 53315, 53322, 53323, 53330, 53337, 53338, 53339, 53345, 53346, 53347, 53354, 53355, 53363, 53369, 53378, 53386, 53387, 53393]
def posList : List (Nat × Nat) := [(53201, 2), (53205, 1), (53206, 1), (53207, 1), (53209, 2), (53211, 2), (53213, 1), (53215, 1), (53221, 1), (53222, 1), (53223, 1), (53227, 2), (53229, 1), (53230, 1), (53231, 1), (53233, 2), (53237, 1), (53238, 3), (53239, 1), (53242, 2), (53243, 2), (53245, 1), (53246, 3), (53247, 1), (53249, 2), (53251, 2), (53254, 1), (53255, 1), (53259, 2), (53261, 1), (53265, 2), (53266, 2), (53269, 1), (53270, 1), (53273, 2), (53277, 1), (53278, 1), (53279, 1), (53281, 2), (53282, 2), (53283, 2), (53285, 1), (53286, 1), (53287, 1), (53291, 2), (53293, 3), (53294, 1), (53295, 1), (53297, 2), (53301, 1), (53302, 1), (53303, 1), (53309, 1), (53310, 1), (53311, 1), (53314, 2), (53317, 1), (53318, 1), (53319, 1), (53321, 2), (53326, 1), (53327, 1), (53329, 4), (53331, 2), (53333, 1), (53335, 1), (53341, 1), (53342, 1), (53349, 1), (53351, 3), (53353, 2), (53357, 3), (53358, 1), (53359, 1), (53362, 2), (53365, 1), (53366, 1), (53367, 1), (53373, 1), (53374, 1), (53377, 2), (53381, 1), (53382, 1), (53383, 1), (53385, 2), (53389, 1), (53390, 1), (53394, 2), (53395, 2), (53398, 1), (53399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero267F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos267F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck267F

#print axioms MonskyCheck267F.sel_zero267F
#print axioms MonskyCheck267F.sel_pos267F
