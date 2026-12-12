/-
  bsd/MonskyCheck387F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 77201 ≤ n ≤ 77400, the lists of
  bsd/MonskyCheck387, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero387F   s₂(n) = 0 for every n in zeroList
    sel_pos387F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck387F
open MonskyCheck MonskyFast

def zeroList : List Nat := [77203, 77209, 77219, 77241, 77243, 77258, 77259, 77267, 77289, 77290, 77291, 77297, 77298, 77306, 77313, 77323, 77331, 77338, 77339, 77347, 77354, 77363, 77379, 77385, 77386, 77394, 77395]
def posList : List (Nat × Nat) := [(77201, 2), (77205, 1), (77206, 1), (77207, 1), (77210, 2), (77213, 1), (77214, 1), (77215, 1), (77217, 2), (77218, 2), (77221, 1), (77222, 1), (77223, 1), (77226, 2), (77227, 2), (77230, 1), (77231, 1), (77235, 2), (77237, 1), (77239, 1), (77242, 2), (77245, 1), (77246, 1), (77249, 2), (77251, 2), (77253, 1), (77255, 1), (77257, 2), (77261, 1), (77262, 1), (77263, 1), (77266, 2), (77269, 1), (77270, 1), (77271, 1), (77277, 1), (77278, 1), (77279, 1), (77281, 2), (77282, 2), (77285, 1), (77286, 1), (77287, 1), (77293, 1), (77294, 1), (77295, 1), (77299, 2), (77302, 1), (77303, 3), (77305, 2), (77307, 2), (77309, 1), (77311, 3), (77314, 2), (77317, 1), (77318, 1), (77321, 2), (77327, 1), (77329, 2), (77330, 2), (77333, 1), (77334, 3), (77335, 1), (77341, 3), (77342, 1), (77343, 1), (77345, 2), (77349, 1), (77351, 1), (77353, 2), (77357, 1), (77358, 1), (77359, 1), (77361, 2), (77362, 2), (77365, 1), (77366, 1), (77367, 1), (77369, 2), (77370, 2), (77374, 1), (77377, 2), (77378, 2), (77381, 1), (77383, 1), (77387, 2), (77389, 3), (77390, 1), (77393, 2), (77397, 1), (77398, 1), (77399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero387F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos387F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck387F

#print axioms MonskyCheck387F.sel_zero387F
#print axioms MonskyCheck387F.sel_pos387F
