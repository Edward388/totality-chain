/-
  bsd/MonskyCheck122F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 24201 ≤ n ≤ 24400, the lists of
  bsd/MonskyCheck122, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero122F   s₂(n) = 0 for every n in zeroList
    sel_pos122F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck122F
open MonskyCheck MonskyFast

def zeroList : List Nat := [24202, 24203, 24209, 24218, 24227, 24233, 24234, 24235, 24243, 24249, 24251, 24265, 24266, 24274, 24289, 24290, 24298, 24306, 24314, 24330, 24331, 24338, 24339, 24347, 24369, 24370, 24371, 24377, 24379, 24394]
def posList : List (Nat × Nat) := [(24205, 1), (24207, 1), (24211, 2), (24213, 1), (24214, 1), (24215, 1), (24217, 2), (24221, 1), (24222, 1), (24223, 1), (24226, 2), (24229, 1), (24230, 1), (24231, 1), (24238, 1), (24239, 1), (24241, 2), (24242, 2), (24245, 1), (24247, 1), (24253, 1), (24254, 1), (24257, 2), (24258, 2), (24259, 2), (24261, 1), (24262, 1), (24263, 1), (24267, 2), (24269, 1), (24270, 1), (24271, 1), (24277, 1), (24278, 1), (24279, 1), (24281, 2), (24283, 2), (24285, 1), (24286, 1), (24287, 1), (24293, 3), (24294, 1), (24295, 1), (24297, 2), (24301, 1), (24302, 1), (24303, 1), (24305, 2), (24307, 2), (24310, 1), (24311, 3), (24313, 2), (24315, 2), (24317, 1), (24319, 1), (24322, 2), (24323, 2), (24326, 1), (24329, 2), (24333, 1), (24335, 3), (24337, 2), (24341, 1), (24342, 3), (24343, 1), (24346, 2), (24349, 3), (24351, 1), (24355, 2), (24357, 1), (24358, 1), (24359, 1), (24361, 2), (24362, 2), (24365, 1), (24366, 1), (24373, 1), (24374, 1), (24378, 2), (24382, 1), (24383, 1), (24385, 2), (24386, 2), (24387, 2), (24391, 1), (24393, 2), (24395, 2), (24397, 1), (24398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero122F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos122F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck122F

#print axioms MonskyCheck122F.sel_zero122F
#print axioms MonskyCheck122F.sel_pos122F
