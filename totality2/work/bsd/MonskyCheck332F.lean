/-
  bsd/MonskyCheck332F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 66201 ≤ n ≤ 66400, the lists of
  bsd/MonskyCheck332, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero332F   s₂(n) = 0 for every n in zeroList
    sel_pos332F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck332F
open MonskyCheck MonskyFast

def zeroList : List Nat := [66201, 66202, 66203, 66209, 66210, 66211, 66218, 66219, 66233, 66235, 66242, 66257, 66266, 66273, 66274, 66282, 66290, 66298, 66307, 66314, 66315, 66329, 66345, 66347, 66354, 66355, 66362, 66363, 66369, 66370, 66378, 66385, 66386]
def posList : List (Nat × Nat) := [(66205, 3), (66206, 3), (66207, 1), (66214, 1), (66215, 1), (66217, 2), (66221, 1), (66223, 1), (66226, 2), (66227, 2), (66229, 1), (66230, 1), (66234, 2), (66237, 1), (66238, 1), (66239, 1), (66241, 2), (66243, 2), (66245, 3), (66246, 1), (66247, 1), (66251, 2), (66253, 1), (66254, 1), (66255, 1), (66259, 2), (66261, 1), (66262, 1), (66263, 1), (66265, 2), (66269, 1), (66271, 1), (66277, 1), (66278, 1), (66279, 1), (66281, 2), (66283, 2), (66286, 1), (66287, 1), (66289, 2), (66291, 2), (66293, 1), (66295, 1), (66299, 2), (66301, 1), (66302, 1), (66305, 2), (66306, 2), (66310, 1), (66311, 3), (66313, 2), (66317, 3), (66318, 1), (66319, 1), (66322, 2), (66323, 2), (66326, 1), (66327, 1), (66331, 2), (66333, 1), (66334, 3), (66335, 1), (66337, 2), (66338, 2), (66341, 1), (66342, 1), (66343, 1), (66349, 1), (66351, 1), (66353, 2), (66358, 1), (66359, 1), (66361, 2), (66365, 1), (66367, 1), (66371, 2), (66373, 1), (66374, 3), (66377, 2), (66379, 2), (66381, 3), (66382, 1), (66383, 1), (66387, 2), (66389, 1), (66390, 1), (66391, 1), (66394, 2), (66397, 1), (66398, 1), (66399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero332F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos332F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck332F

#print axioms MonskyCheck332F.sel_zero332F
#print axioms MonskyCheck332F.sel_pos332F
