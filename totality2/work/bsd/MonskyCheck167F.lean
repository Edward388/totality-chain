/-
  bsd/MonskyCheck167F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 33201 ≤ n ≤ 33400, the lists of
  bsd/MonskyCheck167, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero167F   s₂(n) = 0 for every n in zeroList
    sel_pos167F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck167F
open MonskyCheck MonskyFast

def zeroList : List Nat := [33202, 33203, 33209, 33211, 33217, 33226, 33227, 33234, 33242, 33243, 33249, 33297, 33322, 33330, 33331, 33338, 33347, 33355, 33370, 33378, 33385, 33386, 33387, 33393, 33394]
def posList : List (Nat × Nat) := [(33205, 3), (33206, 1), (33207, 1), (33213, 1), (33214, 1), (33215, 3), (33218, 4), (33221, 1), (33223, 1), (33229, 1), (33230, 1), (33231, 1), (33233, 2), (33238, 1), (33239, 1), (33241, 2), (33245, 3), (33247, 1), (33251, 2), (33253, 1), (33254, 1), (33257, 2), (33258, 2), (33259, 2), (33261, 1), (33262, 1), (33263, 1), (33265, 2), (33266, 2), (33267, 2), (33269, 3), (33270, 1), (33274, 2), (33277, 1), (33278, 3), (33279, 1), (33281, 2), (33283, 2), (33285, 1), (33286, 3), (33287, 1), (33289, 2), (33290, 2), (33294, 1), (33295, 1), (33298, 2), (33299, 2), (33301, 1), (33302, 1), (33303, 1), (33305, 2), (33306, 2), (33307, 2), (33310, 1), (33311, 1), (33313, 2), (33314, 2), (33315, 2), (33317, 1), (33319, 1), (33321, 2), (33323, 2), (33326, 1), (33329, 2), (33333, 1), (33334, 1), (33335, 1), (33337, 2), (33339, 2), (33341, 1), (33342, 1), (33343, 1), (33346, 2), (33349, 1), (33351, 1), (33353, 2), (33357, 1), (33358, 1), (33359, 1), (33361, 4), (33362, 2), (33365, 1), (33366, 3), (33367, 1), (33371, 2), (33373, 1), (33374, 1), (33377, 2), (33379, 2), (33382, 1), (33383, 1), (33389, 1), (33391, 1), (33395, 2), (33397, 1), (33398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero167F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos167F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck167F

#print axioms MonskyCheck167F.sel_zero167F
#print axioms MonskyCheck167F.sel_pos167F
