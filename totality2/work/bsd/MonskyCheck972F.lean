/-
  bsd/MonskyCheck972F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 194201 ≤ n ≤ 194400, the lists of
  bsd/MonskyCheck972, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero972F   s₂(n) = 0 for every n in zeroList
    sel_pos972F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck972F
open MonskyCheck MonskyFast

def zeroList : List Nat := [194203, 194210, 194217, 194226, 194227, 194233, 194234, 194235, 194241, 194249, 194251, 194259, 194266, 194267, 194273, 194282, 194289, 194290, 194291, 194297, 194299, 194313, 194314, 194315, 194323, 194330, 194331, 194345, 194347, 194370, 194371, 194378, 194379, 194386, 194394, 194395]
def posList : List (Nat × Nat) := [(194201, 2), (194206, 1), (194207, 1), (194209, 2), (194213, 3), (194214, 1), (194215, 1), (194219, 2), (194221, 1), (194222, 1), (194223, 1), (194230, 1), (194231, 1), (194237, 1), (194239, 1), (194242, 2), (194243, 2), (194245, 1), (194246, 1), (194253, 1), (194254, 1), (194255, 1), (194257, 2), (194258, 4), (194261, 1), (194262, 3), (194263, 1), (194269, 1), (194270, 1), (194277, 1), (194278, 1), (194279, 1), (194281, 2), (194286, 1), (194287, 1), (194293, 1), (194294, 1), (194295, 1), (194298, 2), (194302, 1), (194303, 1), (194305, 2), (194306, 2), (194307, 2), (194309, 1), (194311, 1), (194317, 1), (194318, 1), (194321, 2), (194322, 2), (194327, 3), (194329, 2), (194333, 3), (194335, 1), (194338, 2), (194339, 2), (194341, 1), (194342, 1), (194343, 1), (194349, 1), (194351, 1), (194353, 2), (194354, 2), (194357, 1), (194358, 1), (194359, 1), (194361, 2), (194362, 2), (194363, 2), (194365, 1), (194366, 1), (194367, 1), (194369, 2), (194374, 1), (194377, 2), (194381, 1), (194385, 2), (194387, 2), (194389, 1), (194390, 1), (194393, 2), (194397, 1), (194399, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero972F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos972F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck972F

#print axioms MonskyCheck972F.sel_zero972F
#print axioms MonskyCheck972F.sel_pos972F
