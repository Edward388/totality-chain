/-
  bsd/MonskyCheck222F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 44201 ≤ n ≤ 44400, the lists of
  bsd/MonskyCheck222, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero222F   s₂(n) = 0 for every n in zeroList
    sel_pos222F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck222F
open MonskyCheck MonskyFast

def zeroList : List Nat := [44202, 44203, 44209, 44210, 44218, 44219, 44241, 44242, 44243, 44259, 44266, 44267, 44282, 44283, 44297, 44299, 44313, 44314, 44315, 44323, 44330, 44331, 44337, 44339, 44346, 44354, 44355, 44363, 44371, 44378, 44385, 44395]
def posList : List (Nat × Nat) := [(44201, 2), (44205, 1), (44207, 1), (44211, 2), (44213, 1), (44214, 3), (44215, 1), (44221, 1), (44222, 1), (44223, 1), (44227, 2), (44229, 1), (44230, 1), (44231, 1), (44233, 2), (44234, 2), (44237, 1), (44238, 1), (44239, 1), (44245, 3), (44246, 1), (44249, 2), (44251, 4), (44254, 1), (44255, 1), (44257, 2), (44258, 2), (44261, 1), (44263, 1), (44265, 2), (44269, 1), (44270, 1), (44273, 2), (44274, 2), (44277, 1), (44279, 1), (44281, 2), (44285, 1), (44287, 1), (44290, 2), (44291, 2), (44293, 1), (44294, 1), (44295, 1), (44301, 1), (44302, 1), (44303, 3), (44305, 2), (44306, 2), (44309, 1), (44310, 1), (44311, 3), (44317, 1), (44318, 1), (44319, 1), (44321, 2), (44322, 2), (44326, 1), (44327, 1), (44329, 2), (44333, 1), (44335, 1), (44338, 2), (44341, 1), (44342, 1), (44347, 2), (44349, 1), (44351, 1), (44353, 4), (44357, 1), (44358, 3), (44359, 3), (44362, 2), (44365, 1), (44366, 1), (44367, 1), (44369, 2), (44373, 1), (44374, 3), (44377, 2), (44381, 1), (44382, 1), (44383, 1), (44386, 2), (44387, 2), (44389, 1), (44390, 1), (44391, 1), (44393, 2), (44398, 3), (44399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero222F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos222F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck222F

#print axioms MonskyCheck222F.sel_zero222F
#print axioms MonskyCheck222F.sel_pos222F
