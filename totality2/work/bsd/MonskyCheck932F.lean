/-
  bsd/MonskyCheck932F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 186201 ≤ n ≤ 186400, the lists of
  bsd/MonskyCheck932, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero932F   s₂(n) = 0 for every n in zeroList
    sel_pos932F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck932F
open MonskyCheck MonskyFast

def zeroList : List Nat := [186203, 186211, 186218, 186227, 186233, 186234, 186241, 186242, 186243, 186257, 186259, 186266, 186267, 186274, 186283, 186290, 186297, 186299, 186305, 186306, 186307, 186313, 186314, 186322, 186323, 186330, 186331, 186339, 186353, 186370, 186378, 186379, 186387, 186393, 186394]
def posList : List (Nat × Nat) := [(186202, 2), (186205, 1), (186206, 1), (186207, 1), (186209, 2), (186213, 1), (186214, 1), (186215, 1), (186217, 2), (186221, 3), (186222, 1), (186223, 3), (186226, 2), (186229, 1), (186230, 1), (186231, 1), (186235, 4), (186239, 1), (186247, 1), (186251, 2), (186253, 1), (186254, 3), (186258, 2), (186261, 1), (186262, 1), (186263, 1), (186265, 2), (186269, 3), (186270, 1), (186271, 1), (186277, 1), (186278, 1), (186279, 1), (186281, 2), (186285, 1), (186286, 1), (186287, 1), (186289, 2), (186293, 3), (186294, 1), (186295, 3), (186301, 1), (186302, 1), (186303, 1), (186310, 1), (186311, 1), (186315, 2), (186317, 1), (186319, 1), (186321, 2), (186326, 1), (186329, 2), (186333, 3), (186334, 1), (186335, 1), (186337, 2), (186338, 2), (186341, 1), (186342, 1), (186343, 1), (186346, 2), (186349, 1), (186351, 1), (186355, 2), (186357, 1), (186358, 1), (186359, 1), (186361, 4), (186362, 2), (186365, 1), (186366, 1), (186367, 1), (186369, 2), (186371, 4), (186373, 1), (186374, 1), (186377, 2), (186382, 1), (186383, 1), (186385, 2), (186386, 4), (186389, 1), (186391, 1), (186395, 2), (186397, 1), (186398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero932F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos932F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck932F

#print axioms MonskyCheck932F.sel_zero932F
#print axioms MonskyCheck932F.sel_pos932F
