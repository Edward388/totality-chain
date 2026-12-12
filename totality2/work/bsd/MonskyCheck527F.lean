/-
  bsd/MonskyCheck527F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 105201 ≤ n ≤ 105400, the lists of
  bsd/MonskyCheck527, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero527F   s₂(n) = 0 for every n in zeroList
    sel_pos527F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck527F
open MonskyCheck MonskyFast

def zeroList : List Nat := [105211, 105226, 105227, 105234, 105235, 105241, 105243, 105249, 105251, 105257, 105258, 105274, 105281, 105283, 105289, 105297, 105298, 105306, 105314, 105321, 105322, 105323, 105330, 105331, 105347, 105362, 105370, 105371, 105379, 105385, 105386, 105387, 105395]
def posList : List (Nat × Nat) := [(105202, 2), (105205, 1), (105206, 1), (105207, 1), (105209, 2), (105213, 1), (105214, 1), (105215, 1), (105217, 2), (105218, 2), (105221, 1), (105222, 3), (105223, 1), (105229, 1), (105230, 1), (105231, 1), (105233, 2), (105238, 1), (105239, 1), (105242, 2), (105245, 1), (105247, 1), (105253, 1), (105254, 1), (105259, 2), (105261, 1), (105262, 1), (105263, 1), (105265, 2), (105266, 2), (105267, 2), (105269, 1), (105277, 1), (105278, 1), (105279, 1), (105285, 1), (105286, 1), (105290, 2), (105293, 1), (105294, 1), (105295, 1), (105299, 2), (105302, 1), (105303, 1), (105305, 2), (105307, 2), (105310, 1), (105311, 1), (105313, 2), (105315, 2), (105317, 1), (105319, 1), (105326, 1), (105329, 2), (105333, 1), (105334, 1), (105335, 1), (105337, 2), (105338, 2), (105339, 2), (105341, 1), (105342, 1), (105343, 1), (105346, 2), (105349, 3), (105351, 1), (105353, 2), (105355, 2), (105357, 1), (105358, 1), (105359, 1), (105361, 2), (105365, 3), (105366, 3), (105367, 1), (105369, 2), (105373, 1), (105374, 1), (105377, 2), (105378, 2), (105382, 1), (105383, 1), (105389, 1), (105394, 2), (105397, 1), (105398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero527F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos527F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck527F

#print axioms MonskyCheck527F.sel_zero527F
#print axioms MonskyCheck527F.sel_pos527F
