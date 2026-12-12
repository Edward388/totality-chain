/-
  bsd/MonskyCheck62F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 12201 ≤ n ≤ 12400, the lists of
  bsd/MonskyCheck62, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero62F   s₂(n) = 0 for every n in zeroList
    sel_pos62F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck62F
open MonskyCheck MonskyFast

def zeroList : List Nat := [12202, 12203, 12210, 12211, 12217, 12218, 12219, 12227, 12235, 12243, 12251, 12265, 12266, 12273, 12282, 12283, 12290, 12291, 12297, 12305, 12315, 12322, 12323, 12345, 12346, 12347, 12353, 12355, 12363, 12370, 12379, 12386, 12394, 12395]
def posList : List (Nat × Nat) := [(12205, 3), (12206, 3), (12207, 3), (12209, 2), (12214, 1), (12215, 1), (12223, 1), (12226, 2), (12229, 1), (12230, 1), (12233, 2), (12234, 2), (12237, 1), (12238, 1), (12239, 1), (12241, 2), (12242, 2), (12245, 3), (12246, 1), (12247, 1), (12253, 1), (12254, 1), (12255, 1), (12257, 2), (12259, 2), (12261, 1), (12262, 1), (12263, 1), (12269, 1), (12270, 3), (12271, 1), (12277, 1), (12278, 1), (12279, 1), (12281, 2), (12286, 1), (12287, 1), (12289, 2), (12293, 1), (12295, 1), (12298, 2), (12301, 1), (12302, 1), (12306, 2), (12307, 2), (12309, 1), (12310, 1), (12311, 1), (12313, 2), (12314, 2), (12317, 3), (12318, 1), (12319, 1), (12326, 1), (12327, 1), (12329, 2), (12331, 2), (12333, 1), (12334, 1), (12335, 1), (12338, 2), (12341, 1), (12343, 1), (12349, 1), (12351, 1), (12354, 2), (12358, 1), (12359, 3), (12361, 2), (12362, 2), (12365, 1), (12367, 1), (12369, 2), (12371, 2), (12373, 1), (12374, 1), (12377, 2), (12378, 2), (12381, 1), (12382, 1), (12383, 1), (12385, 2), (12387, 2), (12389, 3), (12390, 1), (12391, 1), (12398, 1), (12399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero62F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos62F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck62F

#print axioms MonskyCheck62F.sel_zero62F
#print axioms MonskyCheck62F.sel_pos62F
