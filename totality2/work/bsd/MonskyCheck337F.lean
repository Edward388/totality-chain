/-
  bsd/MonskyCheck337F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 67201 ≤ n ≤ 67400, the lists of
  bsd/MonskyCheck337, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero337F   s₂(n) = 0 for every n in zeroList
    sel_pos337F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck337F
open MonskyCheck MonskyFast

def zeroList : List Nat := [67211, 67218, 67219, 67226, 67227, 67233, 67241, 67242, 67243, 67249, 67251, 67258, 67259, 67265, 67267, 67274, 67290, 67298, 67299, 67305, 67307, 67313, 67314, 67315, 67330, 67339, 67354, 67363, 67370, 67371, 67377, 67378, 67379, 67386, 67387, 67393, 67395]
def posList : List (Nat × Nat) := [(67201, 2), (67202, 2), (67205, 3), (67206, 1), (67207, 3), (67209, 2), (67210, 2), (67213, 1), (67214, 1), (67215, 1), (67217, 2), (67222, 1), (67223, 1), (67229, 1), (67231, 1), (67234, 2), (67235, 2), (67237, 1), (67238, 1), (67245, 1), (67246, 1), (67247, 1), (67253, 1), (67254, 1), (67255, 1), (67261, 1), (67263, 1), (67269, 1), (67271, 1), (67273, 2), (67278, 1), (67279, 1), (67281, 2), (67282, 2), (67283, 2), (67285, 1), (67286, 1), (67287, 1), (67289, 2), (67291, 2), (67294, 1), (67295, 1), (67297, 2), (67301, 1), (67303, 1), (67306, 2), (67309, 1), (67310, 1), (67317, 1), (67318, 1), (67319, 1), (67321, 2), (67322, 2), (67323, 2), (67327, 1), (67331, 2), (67333, 1), (67334, 1), (67341, 1), (67342, 1), (67343, 1), (67345, 2), (67346, 2), (67349, 1), (67351, 1), (67353, 2), (67355, 2), (67357, 1), (67358, 1), (67359, 1), (67361, 2), (67362, 2), (67366, 1), (67367, 3), (67369, 2), (67373, 3), (67381, 1), (67382, 1), (67385, 2), (67389, 1), (67390, 1), (67391, 1), (67394, 2), (67398, 3), (67399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero337F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos337F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck337F

#print axioms MonskyCheck337F.sel_zero337F
#print axioms MonskyCheck337F.sel_pos337F
