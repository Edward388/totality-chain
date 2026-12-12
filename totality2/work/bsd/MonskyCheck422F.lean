/-
  bsd/MonskyCheck422F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 84201 ≤ n ≤ 84400, the lists of
  bsd/MonskyCheck422, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero422F   s₂(n) = 0 for every n in zeroList
    sel_pos422F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck422F
open MonskyCheck MonskyFast

def zeroList : List Nat := [84202, 84209, 84211, 84218, 84233, 84234, 84235, 84251, 84265, 84274, 84290, 84291, 84297, 84298, 84299, 84306, 84307, 84314, 84322, 84345, 84347, 84353, 84362, 84369, 84370, 84371, 84379, 84385, 84394]
def posList : List (Nat × Nat) := [(84201, 2), (84203, 2), (84205, 1), (84206, 3), (84207, 1), (84210, 2), (84214, 1), (84215, 1), (84217, 2), (84219, 2), (84221, 1), (84223, 1), (84226, 2), (84227, 2), (84229, 1), (84230, 1), (84237, 1), (84238, 1), (84239, 1), (84241, 2), (84242, 2), (84243, 2), (84245, 1), (84246, 1), (84247, 1), (84253, 1), (84254, 3), (84255, 1), (84257, 2), (84259, 2), (84261, 1), (84262, 1), (84263, 1), (84266, 2), (84269, 1), (84271, 1), (84273, 2), (84277, 1), (84278, 1), (84279, 3), (84281, 2), (84282, 2), (84283, 2), (84286, 1), (84287, 3), (84289, 2), (84293, 3), (84295, 1), (84301, 1), (84302, 1), (84305, 2), (84309, 1), (84310, 1), (84311, 1), (84313, 2), (84315, 2), (84317, 1), (84318, 1), (84319, 1), (84323, 2), (84326, 3), (84327, 1), (84333, 1), (84334, 1), (84335, 1), (84338, 2), (84341, 1), (84342, 1), (84343, 3), (84346, 2), (84349, 1), (84351, 1), (84354, 2), (84355, 2), (84358, 1), (84359, 1), (84361, 2), (84363, 2), (84365, 1), (84367, 1), (84373, 1), (84374, 1), (84377, 2), (84381, 1), (84382, 3), (84383, 1), (84386, 2), (84387, 2), (84389, 1), (84390, 3), (84391, 1), (84395, 2), (84397, 1), (84398, 1), (84399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero422F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos422F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck422F

#print axioms MonskyCheck422F.sel_zero422F
#print axioms MonskyCheck422F.sel_pos422F
