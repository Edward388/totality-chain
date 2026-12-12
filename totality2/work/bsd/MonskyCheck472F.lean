/-
  bsd/MonskyCheck472F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 94201 ≤ n ≤ 94400, the lists of
  bsd/MonskyCheck472, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero472F   s₂(n) = 0 for every n in zeroList
    sel_pos472F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck472F
open MonskyCheck MonskyFast

def zeroList : List Nat := [94209, 94210, 94211, 94218, 94219, 94226, 94233, 94242, 94251, 94281, 94291, 94298, 94305, 94306, 94307, 94314, 94315, 94330, 94331, 94353, 94354, 94355, 94362, 94369, 94370, 94377, 94378, 94379, 94386, 94387]
def posList : List (Nat × Nat) := [(94201, 2), (94202, 2), (94205, 1), (94206, 1), (94207, 1), (94213, 1), (94215, 1), (94217, 2), (94222, 1), (94223, 1), (94229, 1), (94231, 1), (94234, 2), (94235, 2), (94237, 1), (94238, 1), (94241, 2), (94243, 2), (94245, 1), (94246, 1), (94247, 3), (94253, 1), (94254, 1), (94255, 1), (94258, 2), (94261, 1), (94262, 1), (94263, 1), (94265, 2), (94267, 2), (94270, 1), (94271, 1), (94273, 2), (94274, 2), (94277, 1), (94278, 1), (94279, 1), (94282, 4), (94283, 2), (94285, 3), (94286, 1), (94287, 1), (94289, 2), (94290, 2), (94294, 1), (94295, 1), (94297, 2), (94301, 1), (94303, 1), (94309, 1), (94310, 1), (94313, 2), (94317, 1), (94318, 1), (94319, 1), (94321, 2), (94322, 2), (94323, 2), (94326, 1), (94327, 1), (94333, 1), (94334, 1), (94335, 1), (94337, 2), (94339, 2), (94341, 1), (94342, 1), (94343, 1), (94345, 2), (94346, 2), (94349, 1), (94351, 1), (94357, 3), (94358, 1), (94359, 1), (94361, 2), (94363, 2), (94366, 1), (94367, 1), (94371, 2), (94373, 1), (94381, 1), (94382, 1), (94385, 2), (94389, 1), (94390, 1), (94391, 1), (94393, 2), (94394, 2), (94395, 2), (94397, 1), (94398, 1), (94399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero472F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos472F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck472F

#print axioms MonskyCheck472F.sel_zero472F
#print axioms MonskyCheck472F.sel_pos472F
