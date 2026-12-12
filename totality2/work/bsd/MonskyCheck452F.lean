/-
  bsd/MonskyCheck452F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 90201 ≤ n ≤ 90400, the lists of
  bsd/MonskyCheck452, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero452F   s₂(n) = 0 for every n in zeroList
    sel_pos452F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck452F
open MonskyCheck MonskyFast

def zeroList : List Nat := [90202, 90203, 90210, 90226, 90227, 90233, 90235, 90249, 90251, 90257, 90265, 90267, 90273, 90282, 90283, 90290, 90323, 90329, 90331, 90339, 90347, 90355, 90362, 90363, 90371, 90379, 90386, 90394]
def posList : List (Nat × Nat) := [(90201, 2), (90205, 3), (90206, 1), (90211, 2), (90213, 1), (90214, 3), (90215, 1), (90217, 2), (90218, 2), (90219, 2), (90221, 1), (90222, 1), (90223, 3), (90229, 1), (90230, 3), (90231, 1), (90237, 1), (90238, 1), (90239, 1), (90241, 2), (90242, 2), (90245, 3), (90247, 1), (90253, 1), (90254, 1), (90255, 1), (90259, 2), (90262, 1), (90263, 1), (90269, 1), (90271, 1), (90274, 2), (90277, 1), (90278, 1), (90281, 2), (90285, 1), (90286, 3), (90287, 1), (90289, 2), (90291, 2), (90293, 1), (90294, 1), (90295, 1), (90298, 2), (90299, 2), (90301, 3), (90302, 1), (90303, 1), (90305, 2), (90309, 1), (90310, 1), (90311, 1), (90313, 2), (90314, 2), (90317, 3), (90318, 1), (90319, 1), (90321, 2), (90322, 2), (90326, 1), (90327, 1), (90330, 2), (90335, 1), (90337, 2), (90338, 2), (90341, 1), (90343, 1), (90345, 2), (90346, 2), (90349, 1), (90353, 2), (90357, 1), (90358, 1), (90359, 1), (90361, 2), (90365, 1), (90366, 1), (90367, 1), (90370, 2), (90373, 1), (90374, 3), (90377, 2), (90381, 1), (90382, 1), (90383, 1), (90385, 2), (90389, 3), (90390, 3), (90391, 1), (90393, 2), (90395, 2), (90397, 1), (90398, 1), (90399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero452F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos452F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck452F

#print axioms MonskyCheck452F.sel_zero452F
#print axioms MonskyCheck452F.sel_pos452F
