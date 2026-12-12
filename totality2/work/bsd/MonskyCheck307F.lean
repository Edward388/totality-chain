/-
  bsd/MonskyCheck307F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 61201 ≤ n ≤ 61400, the lists of
  bsd/MonskyCheck307, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero307F   s₂(n) = 0 for every n in zeroList
    sel_pos307F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck307F
open MonskyCheck MonskyFast

def zeroList : List Nat := [61211, 61233, 61235, 61242, 61251, 61257, 61266, 61274, 61282, 61283, 61291, 61305, 61313, 61314, 61315, 61322, 61323, 61329, 61330, 61331, 61337, 61339, 61346, 61354, 61355, 61361, 61363, 61369, 61379, 61387, 61395]
def posList : List (Nat × Nat) := [(61202, 2), (61203, 2), (61205, 3), (61207, 3), (61210, 2), (61213, 1), (61214, 1), (61215, 1), (61217, 2), (61219, 2), (61221, 1), (61222, 1), (61223, 1), (61229, 1), (61230, 1), (61231, 1), (61234, 4), (61237, 1), (61238, 3), (61239, 1), (61241, 2), (61243, 2), (61246, 1), (61247, 3), (61249, 2), (61253, 1), (61255, 1), (61258, 2), (61259, 2), (61261, 1), (61262, 1), (61265, 2), (61267, 2), (61269, 1), (61270, 1), (61271, 1), (61273, 2), (61277, 3), (61278, 1), (61279, 3), (61285, 1), (61286, 1), (61287, 1), (61289, 2), (61293, 1), (61294, 1), (61295, 1), (61297, 2), (61298, 2), (61301, 1), (61302, 1), (61303, 1), (61306, 2), (61307, 2), (61309, 1), (61310, 1), (61311, 1), (61318, 1), (61319, 1), (61321, 2), (61327, 3), (61333, 1), (61334, 3), (61338, 2), (61341, 1), (61342, 1), (61343, 1), (61345, 2), (61349, 1), (61351, 1), (61357, 1), (61358, 1), (61359, 1), (61365, 1), (61366, 1), (61367, 1), (61373, 1), (61374, 1), (61377, 2), (61378, 2), (61381, 1), (61382, 1), (61383, 1), (61385, 2), (61386, 2), (61390, 1), (61391, 1), (61394, 2), (61399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero307F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos307F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck307F

#print axioms MonskyCheck307F.sel_zero307F
#print axioms MonskyCheck307F.sel_pos307F
