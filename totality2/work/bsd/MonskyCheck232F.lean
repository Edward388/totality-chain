/-
  bsd/MonskyCheck232F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 46201 ≤ n ≤ 46400, the lists of
  bsd/MonskyCheck232, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero232F   s₂(n) = 0 for every n in zeroList
    sel_pos232F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck232F
open MonskyCheck MonskyFast

def zeroList : List Nat := [46203, 46210, 46211, 46219, 46226, 46227, 46234, 46235, 46258, 46259, 46265, 46266, 46281, 46297, 46298, 46299, 46307, 46315, 46321, 46329, 46331, 46338, 46339, 46345, 46346, 46347, 46353, 46355, 46363, 46370, 46371, 46378, 46394]
def posList : List (Nat × Nat) := [(46201, 2), (46202, 2), (46205, 3), (46209, 2), (46213, 3), (46214, 1), (46217, 2), (46218, 2), (46221, 1), (46223, 3), (46229, 1), (46230, 1), (46231, 1), (46237, 1), (46238, 1), (46239, 1), (46241, 2), (46243, 2), (46245, 1), (46246, 3), (46247, 1), (46249, 2), (46253, 1), (46254, 1), (46257, 2), (46261, 1), (46262, 1), (46263, 1), (46267, 2), (46270, 1), (46271, 1), (46273, 2), (46274, 4), (46277, 1), (46279, 1), (46282, 2), (46283, 2), (46285, 1), (46286, 1), (46289, 2), (46290, 2), (46291, 2), (46293, 1), (46294, 1), (46295, 1), (46301, 1), (46302, 1), (46303, 1), (46309, 1), (46310, 1), (46311, 1), (46313, 2), (46317, 1), (46318, 1), (46319, 1), (46322, 2), (46326, 1), (46327, 1), (46330, 2), (46333, 1), (46334, 1), (46335, 1), (46337, 2), (46342, 1), (46349, 1), (46351, 1), (46357, 1), (46358, 1), (46361, 2), (46362, 2), (46365, 1), (46366, 1), (46367, 1), (46369, 2), (46373, 1), (46374, 1), (46379, 2), (46381, 1), (46382, 3), (46383, 1), (46385, 2), (46387, 2), (46390, 1), (46391, 3), (46393, 4), (46397, 1), (46398, 1), (46399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero232F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos232F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck232F

#print axioms MonskyCheck232F.sel_zero232F
#print axioms MonskyCheck232F.sel_pos232F
