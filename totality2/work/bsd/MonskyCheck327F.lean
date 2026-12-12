/-
  bsd/MonskyCheck327F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 65201 ≤ n ≤ 65400, the lists of
  bsd/MonskyCheck327, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero327F   s₂(n) = 0 for every n in zeroList
    sel_pos327F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck327F
open MonskyCheck MonskyFast

def zeroList : List Nat := [65202, 65203, 65211, 65217, 65226, 65227, 65235, 65242, 65243, 65267, 65274, 65283, 65291, 65298, 65299, 65306, 65307, 65315, 65321, 65323, 65329, 65337, 65339, 65345, 65346, 65347, 65355, 65361, 65362, 65363, 65369, 65370, 65371, 65377, 65379, 65386, 65387]
def posList : List (Nat × Nat) := [(65201, 2), (65206, 1), (65207, 1), (65209, 2), (65210, 2), (65213, 1), (65215, 1), (65218, 2), (65221, 3), (65222, 1), (65229, 1), (65230, 1), (65231, 3), (65233, 2), (65237, 3), (65238, 1), (65239, 1), (65245, 3), (65246, 3), (65247, 1), (65249, 2), (65251, 2), (65253, 1), (65254, 1), (65255, 3), (65257, 2), (65258, 2), (65261, 1), (65262, 3), (65263, 1), (65265, 2), (65266, 2), (65269, 1), (65270, 1), (65271, 1), (65273, 2), (65278, 1), (65279, 1), (65281, 4), (65282, 2), (65285, 1), (65287, 1), (65289, 2), (65290, 2), (65293, 1), (65294, 1), (65297, 2), (65301, 1), (65302, 1), (65303, 1), (65305, 2), (65309, 1), (65310, 3), (65311, 3), (65318, 1), (65319, 1), (65326, 3), (65327, 1), (65330, 2), (65333, 1), (65334, 1), (65335, 1), (65338, 2), (65342, 1), (65343, 1), (65351, 1), (65353, 2), (65354, 2), (65357, 1), (65359, 1), (65365, 3), (65373, 1), (65374, 1), (65378, 2), (65381, 1), (65382, 1), (65383, 1), (65389, 1), (65390, 1), (65391, 1), (65393, 2), (65395, 2), (65397, 1), (65398, 3), (65399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero327F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos327F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck327F

#print axioms MonskyCheck327F.sel_zero327F
#print axioms MonskyCheck327F.sel_pos327F
