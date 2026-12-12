/-
  bsd/MonskyCheck482F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 96201 ≤ n ≤ 96400, the lists of
  bsd/MonskyCheck482, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero482F   s₂(n) = 0 for every n in zeroList
    sel_pos482F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck482F
open MonskyCheck MonskyFast

def zeroList : List Nat := [96211, 96217, 96218, 96226, 96249, 96259, 96266, 96274, 96283, 96290, 96297, 96298, 96306, 96307, 96314, 96321, 96323, 96331, 96339, 96346, 96355, 96378, 96393, 96394, 96395]
def posList : List (Nat × Nat) := [(96202, 2), (96203, 2), (96205, 3), (96206, 1), (96207, 1), (96209, 2), (96213, 1), (96214, 3), (96215, 1), (96221, 1), (96222, 1), (96223, 1), (96227, 2), (96229, 1), (96230, 1), (96231, 1), (96233, 2), (96234, 2), (96235, 2), (96238, 1), (96239, 1), (96241, 2), (96242, 2), (96243, 2), (96245, 3), (96247, 1), (96251, 2), (96253, 1), (96254, 3), (96257, 2), (96258, 2), (96261, 1), (96262, 1), (96263, 1), (96265, 4), (96267, 2), (96269, 1), (96270, 1), (96271, 1), (96277, 1), (96279, 1), (96281, 2), (96286, 1), (96287, 1), (96289, 2), (96293, 1), (96294, 3), (96295, 1), (96299, 2), (96301, 1), (96302, 1), (96303, 1), (96305, 2), (96310, 1), (96311, 3), (96313, 2), (96315, 2), (96317, 1), (96319, 1), (96322, 2), (96326, 1), (96329, 2), (96333, 1), (96335, 1), (96337, 2), (96338, 2), (96341, 1), (96342, 3), (96343, 1), (96347, 2), (96349, 1), (96351, 1), (96353, 2), (96357, 1), (96358, 1), (96359, 3), (96361, 2), (96362, 2), (96365, 1), (96366, 1), (96367, 1), (96369, 2), (96370, 2), (96371, 2), (96373, 3), (96374, 1), (96377, 2), (96379, 2), (96382, 1), (96385, 4), (96386, 2), (96389, 3), (96391, 1), (96397, 1), (96398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero482F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos482F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck482F

#print axioms MonskyCheck482F.sel_zero482F
#print axioms MonskyCheck482F.sel_pos482F
