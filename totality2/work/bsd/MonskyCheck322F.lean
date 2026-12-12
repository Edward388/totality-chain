/-
  bsd/MonskyCheck322F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 64201 ≤ n ≤ 64400, the lists of
  bsd/MonskyCheck322, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero322F   s₂(n) = 0 for every n in zeroList
    sel_pos322F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck322F
open MonskyCheck MonskyFast

def zeroList : List Nat := [64203, 64209, 64210, 64211, 64218, 64234, 64235, 64241, 64243, 64257, 64266, 64273, 64282, 64283, 64306, 64307, 64315, 64321, 64322, 64329, 64330, 64331, 64338, 64339, 64346, 64347, 64353, 64361, 64362, 64363, 64369, 64370, 64371, 64378, 64379, 64394]
def posList : List (Nat × Nat) := [(64201, 2), (64202, 2), (64205, 3), (64207, 1), (64213, 1), (64214, 1), (64217, 2), (64219, 2), (64221, 1), (64222, 1), (64223, 1), (64226, 4), (64227, 2), (64229, 1), (64230, 1), (64231, 1), (64237, 1), (64238, 1), (64245, 1), (64246, 1), (64247, 3), (64249, 2), (64253, 1), (64254, 1), (64255, 1), (64259, 2), (64261, 1), (64262, 1), (64263, 1), (64265, 2), (64267, 2), (64270, 1), (64271, 1), (64274, 2), (64277, 1), (64279, 1), (64281, 2), (64285, 1), (64286, 1), (64289, 2), (64290, 2), (64291, 2), (64293, 1), (64294, 1), (64295, 1), (64297, 4), (64298, 2), (64299, 2), (64301, 1), (64302, 1), (64303, 1), (64309, 1), (64310, 1), (64311, 1), (64313, 2), (64317, 1), (64318, 1), (64319, 1), (64326, 1), (64327, 1), (64333, 1), (64334, 1), (64335, 1), (64342, 1), (64345, 2), (64349, 1), (64351, 3), (64354, 2), (64355, 2), (64357, 1), (64358, 1), (64365, 1), (64366, 1), (64367, 1), (64373, 1), (64374, 3), (64381, 1), (64382, 1), (64383, 1), (64385, 2), (64390, 1), (64391, 1), (64393, 2), (64397, 1), (64398, 1), (64399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero322F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos322F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck322F

#print axioms MonskyCheck322F.sel_zero322F
#print axioms MonskyCheck322F.sel_pos322F
