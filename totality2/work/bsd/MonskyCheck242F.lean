/-
  bsd/MonskyCheck242F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 48201 ≤ n ≤ 48400, the lists of
  bsd/MonskyCheck242, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero242F   s₂(n) = 0 for every n in zeroList
    sel_pos242F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck242F
open MonskyCheck MonskyFast

def zeroList : List Nat := [48201, 48210, 48211, 48218, 48219, 48227, 48233, 48235, 48241, 48257, 48259, 48266, 48273, 48289, 48291, 48299, 48306, 48307, 48315, 48322, 48354, 48362, 48369, 48371, 48378, 48379, 48386, 48394]
def posList : List (Nat × Nat) := [(48202, 2), (48203, 2), (48205, 3), (48206, 1), (48207, 1), (48209, 2), (48214, 1), (48215, 1), (48217, 2), (48221, 1), (48226, 2), (48229, 3), (48230, 1), (48234, 2), (48237, 1), (48238, 3), (48239, 1), (48242, 2), (48243, 2), (48245, 3), (48246, 1), (48247, 1), (48251, 2), (48253, 3), (48254, 1), (48255, 1), (48261, 1), (48262, 1), (48269, 1), (48270, 3), (48271, 1), (48274, 2), (48277, 1), (48278, 1), (48281, 2), (48282, 2), (48283, 2), (48286, 1), (48287, 1), (48290, 2), (48293, 1), (48295, 1), (48297, 2), (48298, 2), (48301, 1), (48302, 1), (48305, 2), (48309, 1), (48310, 1), (48311, 1), (48313, 2), (48317, 1), (48318, 1), (48319, 1), (48323, 2), (48326, 1), (48327, 1), (48329, 2), (48331, 2), (48333, 1), (48335, 1), (48337, 2), (48338, 2), (48341, 1), (48342, 1), (48343, 1), (48345, 2), (48346, 2), (48347, 2), (48349, 1), (48351, 1), (48353, 2), (48355, 2), (48358, 1), (48359, 1), (48361, 2), (48365, 3), (48367, 1), (48370, 2), (48377, 2), (48381, 1), (48382, 1), (48383, 1), (48385, 2), (48389, 1), (48390, 1), (48391, 3), (48395, 2), (48397, 1), (48398, 1), (48399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero242F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos242F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck242F

#print axioms MonskyCheck242F.sel_zero242F
#print axioms MonskyCheck242F.sel_pos242F
