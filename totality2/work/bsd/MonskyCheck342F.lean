/-
  bsd/MonskyCheck342F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 68201 ≤ n ≤ 68400, the lists of
  bsd/MonskyCheck342, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero342F   s₂(n) = 0 for every n in zeroList
    sel_pos342F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck342F
open MonskyCheck MonskyFast

def zeroList : List Nat := [68203, 68210, 68217, 68218, 68219, 68227, 68233, 68234, 68242, 68243, 68249, 68251, 68267, 68273, 68282, 68290, 68291, 68297, 68298, 68307, 68313, 68314, 68315, 68321, 68323, 68330, 68347, 68354, 68361, 68362, 68370, 68371, 68378, 68385, 68387]
def posList : List (Nat × Nat) := [(68201, 2), (68205, 1), (68206, 1), (68207, 1), (68209, 2), (68213, 1), (68214, 1), (68215, 1), (68221, 3), (68222, 1), (68223, 1), (68226, 2), (68230, 1), (68235, 2), (68237, 3), (68239, 1), (68245, 3), (68246, 1), (68253, 1), (68254, 1), (68255, 3), (68258, 2), (68259, 2), (68261, 1), (68262, 1), (68263, 1), (68266, 2), (68269, 3), (68270, 1), (68271, 1), (68277, 1), (68278, 1), (68279, 1), (68281, 2), (68285, 1), (68286, 1), (68287, 3), (68289, 2), (68293, 1), (68294, 1), (68295, 3), (68299, 2), (68302, 1), (68303, 3), (68305, 2), (68309, 1), (68311, 1), (68317, 3), (68318, 1), (68322, 2), (68326, 1), (68327, 1), (68329, 2), (68331, 2), (68333, 1), (68334, 1), (68335, 1), (68338, 2), (68339, 2), (68341, 1), (68342, 1), (68343, 1), (68345, 2), (68349, 1), (68351, 1), (68353, 2), (68357, 3), (68358, 1), (68359, 1), (68363, 2), (68366, 1), (68367, 1), (68369, 2), (68374, 1), (68377, 2), (68379, 2), (68381, 1), (68383, 3), (68386, 2), (68389, 1), (68390, 1), (68393, 2), (68394, 2), (68395, 2), (68397, 1), (68398, 1), (68399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero342F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos342F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck342F

#print axioms MonskyCheck342F.sel_zero342F
#print axioms MonskyCheck342F.sel_pos342F
