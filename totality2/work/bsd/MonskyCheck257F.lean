/-
  bsd/MonskyCheck257F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 51201 ≤ n ≤ 51400, the lists of
  bsd/MonskyCheck257, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero257F   s₂(n) = 0 for every n in zeroList
    sel_pos257F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck257F
open MonskyCheck MonskyFast

def zeroList : List Nat := [51203, 51226, 51233, 51234, 51235, 51242, 51243, 51274, 51281, 51283, 51297, 51298, 51299, 51306, 51307, 51321, 51323, 51337, 51338, 51347, 51362, 51369, 51377, 51378, 51386, 51387, 51393]
def posList : List (Nat × Nat) := [(51202, 2), (51206, 1), (51209, 2), (51211, 2), (51213, 1), (51214, 1), (51215, 1), (51217, 2), (51218, 2), (51221, 1), (51222, 1), (51223, 1), (51227, 2), (51229, 1), (51230, 1), (51231, 1), (51238, 3), (51239, 1), (51241, 2), (51245, 1), (51247, 1), (51249, 2), (51251, 2), (51253, 1), (51257, 2), (51258, 2), (51259, 2), (51261, 1), (51263, 1), (51265, 2), (51266, 2), (51267, 2), (51269, 1), (51270, 1), (51271, 1), (51277, 1), (51278, 1), (51279, 1), (51285, 1), (51286, 1), (51287, 1), (51289, 2), (51290, 2), (51293, 1), (51294, 1), (51295, 1), (51302, 3), (51305, 2), (51310, 1), (51311, 1), (51314, 2), (51315, 2), (51317, 1), (51319, 3), (51322, 2), (51326, 1), (51329, 2), (51330, 2), (51331, 2), (51333, 1), (51334, 1), (51335, 1), (51339, 2), (51341, 1), (51342, 1), (51343, 1), (51346, 2), (51349, 1), (51351, 1), (51353, 2), (51355, 2), (51357, 1), (51358, 1), (51359, 3), (51361, 2), (51365, 1), (51366, 1), (51367, 3), (51370, 2), (51371, 2), (51373, 1), (51374, 3), (51379, 2), (51382, 1), (51383, 1), (51385, 2), (51389, 1), (51391, 1), (51394, 2), (51395, 2), (51397, 1), (51398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero257F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos257F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck257F

#print axioms MonskyCheck257F.sel_zero257F
#print axioms MonskyCheck257F.sel_pos257F
