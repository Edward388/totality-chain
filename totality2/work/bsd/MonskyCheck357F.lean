/-
  bsd/MonskyCheck357F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 71201 ≤ n ≤ 71400, the lists of
  bsd/MonskyCheck357, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero357F   s₂(n) = 0 for every n in zeroList
    sel_pos357F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck357F
open MonskyCheck MonskyFast

def zeroList : List Nat := [71202, 71227, 71241, 71242, 71243, 71258, 71259, 71266, 71267, 71274, 71282, 71291, 71297, 71306, 71314, 71315, 71322, 71330, 71339, 71347, 71354, 71355, 71363, 71371, 71386, 71387, 71394]
def posList : List (Nat × Nat) := [(71201, 2), (71203, 2), (71205, 1), (71206, 1), (71207, 1), (71209, 2), (71210, 2), (71211, 2), (71213, 1), (71214, 1), (71215, 1), (71218, 2), (71219, 2), (71221, 1), (71222, 1), (71223, 1), (71229, 1), (71230, 1), (71231, 1), (71233, 2), (71234, 2), (71237, 1), (71238, 1), (71239, 1), (71245, 3), (71247, 1), (71249, 2), (71251, 2), (71254, 1), (71255, 1), (71257, 2), (71261, 1), (71263, 1), (71265, 2), (71270, 1), (71273, 2), (71277, 1), (71278, 1), (71279, 1), (71281, 2), (71283, 2), (71285, 3), (71287, 1), (71290, 2), (71293, 1), (71294, 1), (71299, 2), (71301, 1), (71302, 1), (71303, 1), (71305, 2), (71309, 1), (71310, 1), (71311, 1), (71313, 2), (71317, 1), (71319, 1), (71321, 2), (71323, 2), (71326, 1), (71327, 1), (71329, 2), (71331, 2), (71333, 1), (71335, 1), (71337, 2), (71338, 2), (71341, 1), (71342, 1), (71345, 2), (71346, 2), (71349, 1), (71351, 3), (71353, 2), (71357, 1), (71358, 1), (71359, 1), (71362, 2), (71365, 1), (71366, 3), (71367, 1), (71369, 2), (71373, 1), (71374, 1), (71377, 2), (71378, 4), (71381, 1), (71382, 1), (71385, 2), (71389, 1), (71391, 1), (71395, 2), (71398, 1), (71399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero357F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos357F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck357F

#print axioms MonskyCheck357F.sel_zero357F
#print axioms MonskyCheck357F.sel_pos357F
