/-
  bsd/MonskyCheck657F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 131201 ≤ n ≤ 131400, the lists of
  bsd/MonskyCheck657, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero657F   s₂(n) = 0 for every n in zeroList
    sel_pos657F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck657F
open MonskyCheck MonskyFast

def zeroList : List Nat := [131203, 131217, 131226, 131227, 131233, 131235, 131242, 131243, 131251, 131258, 131267, 131273, 131289, 131290, 131291, 131298, 131307, 131315, 131322, 131329, 131339, 131354, 131361, 131362, 131363, 131371, 131378, 131379, 131385, 131386, 131393, 131394]
def posList : List (Nat × Nat) := [(131201, 2), (131205, 1), (131207, 1), (131209, 2), (131210, 2), (131213, 1), (131214, 1), (131215, 1), (131218, 2), (131219, 2), (131221, 1), (131223, 1), (131230, 1), (131231, 1), (131234, 2), (131237, 1), (131239, 1), (131241, 2), (131245, 3), (131246, 3), (131249, 2), (131253, 1), (131254, 1), (131255, 1), (131257, 2), (131259, 2), (131261, 3), (131262, 1), (131263, 1), (131266, 2), (131269, 1), (131270, 1), (131277, 1), (131278, 3), (131281, 2), (131282, 4), (131286, 1), (131287, 1), (131293, 1), (131294, 1), (131295, 1), (131297, 2), (131299, 2), (131302, 1), (131303, 1), (131305, 2), (131306, 2), (131309, 1), (131311, 1), (131314, 2), (131317, 1), (131318, 1), (131321, 2), (131323, 2), (131326, 1), (131327, 1), (131330, 2), (131331, 2), (131333, 1), (131334, 1), (131335, 1), (131338, 2), (131341, 3), (131342, 3), (131343, 1), (131345, 2), (131347, 2), (131349, 1), (131351, 1), (131353, 2), (131357, 1), (131358, 1), (131359, 3), (131365, 1), (131366, 1), (131367, 1), (131370, 2), (131374, 1), (131377, 2), (131381, 1), (131387, 2), (131389, 1), (131390, 1), (131395, 2), (131397, 1), (131398, 1), (131399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero657F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos657F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck657F

#print axioms MonskyCheck657F.sel_zero657F
#print axioms MonskyCheck657F.sel_pos657F
