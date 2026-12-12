/-
  bsd/MonskyCheck207F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 41201 ≤ n ≤ 41400, the lists of
  bsd/MonskyCheck207, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero207F   s₂(n) = 0 for every n in zeroList
    sel_pos207F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck207F
open MonskyCheck MonskyFast

def zeroList : List Nat := [41203, 41217, 41218, 41219, 41226, 41227, 41234, 41242, 41243, 41249, 41251, 41259, 41267, 41289, 41298, 41299, 41306, 41313, 41315, 41330, 41338, 41347, 41370, 41371, 41379, 41386, 41387, 41393, 41394, 41395]
def posList : List (Nat × Nat) := [(41201, 2), (41205, 3), (41206, 3), (41207, 3), (41210, 2), (41213, 1), (41214, 1), (41215, 1), (41221, 1), (41222, 1), (41223, 1), (41230, 3), (41231, 1), (41233, 2), (41235, 2), (41237, 1), (41239, 1), (41241, 2), (41245, 1), (41246, 1), (41253, 1), (41254, 1), (41255, 1), (41257, 2), (41263, 1), (41266, 2), (41269, 1), (41270, 1), (41271, 1), (41273, 2), (41277, 1), (41278, 1), (41279, 1), (41281, 2), (41282, 2), (41285, 1), (41286, 1), (41287, 1), (41290, 2), (41291, 2), (41293, 1), (41294, 1), (41295, 1), (41297, 2), (41302, 3), (41303, 3), (41305, 2), (41309, 3), (41311, 1), (41314, 2), (41317, 1), (41318, 3), (41321, 2), (41322, 2), (41326, 1), (41329, 2), (41331, 2), (41333, 1), (41335, 1), (41339, 2), (41341, 1), (41342, 1), (41343, 1), (41345, 2), (41349, 1), (41351, 1), (41353, 2), (41354, 2), (41357, 1), (41358, 1), (41359, 1), (41361, 2), (41362, 2), (41363, 2), (41365, 1), (41366, 1), (41367, 1), (41369, 4), (41374, 3), (41377, 2), (41378, 2), (41381, 1), (41383, 1), (41385, 2), (41389, 1), (41390, 1), (41397, 1), (41398, 1), (41399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero207F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos207F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck207F

#print axioms MonskyCheck207F.sel_zero207F
#print axioms MonskyCheck207F.sel_pos207F
