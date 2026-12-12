/-
  bsd/MonskyCheck467F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 93201 ≤ n ≤ 93400, the lists of
  bsd/MonskyCheck467, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero467F   s₂(n) = 0 for every n in zeroList
    sel_pos467F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck467F
open MonskyCheck MonskyFast

def zeroList : List Nat := [93209, 93210, 93234, 93251, 93259, 93265, 93273, 93274, 93282, 93283, 93290, 93299, 93307, 93315, 93322, 93323, 93331, 93338, 93346, 93353, 93354, 93363, 93369, 93370, 93371, 93385, 93386]
def posList : List (Nat × Nat) := [(93201, 2), (93202, 2), (93203, 2), (93205, 1), (93206, 1), (93207, 1), (93211, 2), (93214, 1), (93215, 1), (93218, 2), (93219, 2), (93221, 3), (93223, 1), (93226, 2), (93227, 2), (93229, 1), (93230, 1), (93233, 2), (93235, 2), (93237, 1), (93238, 1), (93239, 1), (93241, 2), (93242, 2), (93243, 2), (93245, 1), (93246, 1), (93253, 1), (93254, 1), (93255, 1), (93257, 2), (93261, 1), (93262, 1), (93263, 1), (93266, 2), (93269, 1), (93270, 1), (93271, 1), (93277, 1), (93278, 1), (93279, 1), (93281, 2), (93286, 1), (93287, 1), (93289, 2), (93293, 1), (93295, 1), (93297, 2), (93298, 2), (93301, 3), (93302, 1), (93305, 2), (93306, 2), (93309, 1), (93310, 1), (93311, 3), (93313, 2), (93314, 2), (93317, 1), (93318, 1), (93319, 1), (93326, 1), (93327, 1), (93329, 2), (93333, 1), (93334, 1), (93335, 1), (93337, 2), (93341, 1), (93342, 1), (93343, 1), (93349, 1), (93355, 2), (93358, 1), (93359, 3), (93361, 2), (93362, 2), (93365, 1), (93367, 3), (93373, 1), (93374, 1), (93377, 2), (93378, 2), (93379, 2), (93381, 1), (93382, 1), (93383, 1), (93387, 2), (93389, 1), (93390, 1), (93391, 1), (93395, 2), (93397, 1), (93398, 1), (93399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero467F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos467F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck467F

#print axioms MonskyCheck467F.sel_zero467F
#print axioms MonskyCheck467F.sel_pos467F
