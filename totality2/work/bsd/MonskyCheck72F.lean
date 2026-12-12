/-
  bsd/MonskyCheck72F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 14201 ≤ n ≤ 14400, the lists of
  bsd/MonskyCheck72, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero72F   s₂(n) = 0 for every n in zeroList
    sel_pos72F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck72F
open MonskyCheck MonskyFast

def zeroList : List Nat := [14201, 14203, 14217, 14218, 14226, 14227, 14233, 14234, 14235, 14243, 14251, 14267, 14282, 14290, 14291, 14298, 14315, 14323, 14330, 14331, 14338, 14339, 14347, 14361, 14362, 14377, 14378, 14379, 14387]
def posList : List (Nat × Nat) := [(14205, 1), (14206, 1), (14207, 1), (14209, 2), (14213, 1), (14214, 1), (14215, 1), (14219, 2), (14221, 1), (14222, 1), (14223, 1), (14230, 1), (14231, 1), (14237, 1), (14239, 1), (14241, 2), (14242, 2), (14245, 1), (14246, 1), (14249, 2), (14253, 1), (14254, 1), (14255, 1), (14257, 2), (14258, 2), (14261, 1), (14262, 3), (14263, 1), (14266, 2), (14269, 1), (14270, 1), (14271, 1), (14273, 2), (14277, 1), (14279, 1), (14281, 2), (14285, 1), (14286, 1), (14287, 1), (14289, 2), (14293, 1), (14294, 1), (14295, 1), (14299, 2), (14302, 1), (14303, 1), (14305, 2), (14306, 2), (14307, 2), (14309, 3), (14311, 1), (14313, 2), (14314, 2), (14317, 1), (14318, 1), (14321, 2), (14322, 2), (14326, 1), (14327, 1), (14329, 2), (14333, 1), (14334, 1), (14335, 1), (14341, 1), (14342, 1), (14343, 1), (14345, 2), (14349, 1), (14351, 3), (14353, 2), (14354, 2), (14358, 1), (14359, 1), (14363, 2), (14366, 1), (14367, 1), (14369, 2), (14370, 2), (14371, 2), (14374, 1), (14381, 1), (14383, 1), (14385, 2), (14386, 2), (14389, 1), (14390, 1), (14393, 2), (14394, 2), (14395, 2), (14397, 1), (14398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero72F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos72F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck72F

#print axioms MonskyCheck72F.sel_zero72F
#print axioms MonskyCheck72F.sel_pos72F
