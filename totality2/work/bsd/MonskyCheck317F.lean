/-
  bsd/MonskyCheck317F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 63201 ≤ n ≤ 63400, the lists of
  bsd/MonskyCheck317, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero317F   s₂(n) = 0 for every n in zeroList
    sel_pos317F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck317F
open MonskyCheck MonskyFast

def zeroList : List Nat := [63201, 63203, 63211, 63226, 63235, 63242, 63249, 63267, 63282, 63289, 63299, 63307, 63321, 63331, 63339, 63345, 63346, 63347, 63362, 63370, 63379, 63385, 63386, 63393, 63394]
def posList : List (Nat × Nat) := [(63202, 2), (63205, 3), (63209, 2), (63213, 1), (63214, 1), (63215, 1), (63217, 2), (63218, 2), (63219, 2), (63221, 1), (63222, 1), (63223, 3), (63227, 2), (63229, 1), (63230, 1), (63231, 1), (63233, 2), (63237, 1), (63238, 1), (63239, 1), (63241, 2), (63245, 1), (63246, 1), (63247, 1), (63251, 2), (63253, 1), (63254, 1), (63255, 1), (63258, 2), (63262, 1), (63263, 1), (63265, 2), (63266, 2), (63269, 1), (63271, 1), (63273, 2), (63274, 2), (63277, 1), (63278, 1), (63281, 2), (63285, 1), (63286, 1), (63287, 3), (63290, 2), (63293, 1), (63294, 1), (63295, 1), (63298, 2), (63301, 1), (63302, 1), (63303, 1), (63305, 2), (63309, 1), (63310, 1), (63311, 1), (63313, 2), (63314, 2), (63317, 1), (63318, 1), (63319, 3), (63322, 2), (63323, 2), (63326, 1), (63327, 1), (63329, 2), (63330, 2), (63334, 1), (63335, 1), (63337, 2), (63338, 2), (63341, 1), (63343, 1), (63349, 1), (63353, 2), (63354, 2), (63355, 2), (63358, 1), (63359, 3), (63361, 2), (63363, 2), (63365, 1), (63366, 1), (63367, 1), (63371, 2), (63373, 1), (63374, 1), (63377, 2), (63381, 1), (63382, 1), (63383, 1), (63389, 1), (63390, 1), (63391, 1), (63395, 2), (63397, 1), (63398, 1), (63399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero317F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos317F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck317F

#print axioms MonskyCheck317F.sel_zero317F
#print axioms MonskyCheck317F.sel_pos317F
