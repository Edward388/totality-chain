/-
  bsd/MonskyCheck172F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 34201 ≤ n ≤ 34400, the lists of
  bsd/MonskyCheck172, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero172F   s₂(n) = 0 for every n in zeroList
    sel_pos172F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck172F
open MonskyCheck MonskyFast

def zeroList : List Nat := [34210, 34211, 34219, 34226, 34233, 34234, 34235, 34242, 34257, 34259, 34265, 34267, 34282, 34283, 34305, 34315, 34323, 34329, 34330, 34331, 34338, 34339, 34346, 34370, 34377, 34378, 34379, 34386, 34387, 34393, 34395]
def posList : List (Nat × Nat) := [(34201, 2), (34203, 2), (34205, 3), (34206, 1), (34207, 3), (34213, 1), (34214, 1), (34215, 3), (34217, 2), (34221, 1), (34222, 1), (34223, 1), (34229, 1), (34230, 1), (34231, 1), (34237, 1), (34238, 3), (34239, 1), (34241, 4), (34246, 1), (34247, 1), (34249, 2), (34253, 1), (34255, 1), (34258, 2), (34261, 1), (34262, 1), (34266, 2), (34269, 1), (34270, 1), (34271, 1), (34273, 2), (34274, 2), (34277, 1), (34278, 1), (34279, 1), (34285, 1), (34286, 1), (34287, 1), (34289, 2), (34291, 2), (34293, 1), (34294, 1), (34297, 2), (34298, 2), (34301, 1), (34302, 1), (34303, 1), (34306, 2), (34309, 1), (34310, 1), (34311, 1), (34313, 2), (34314, 2), (34318, 1), (34319, 1), (34321, 2), (34327, 1), (34333, 1), (34334, 1), (34337, 2), (34341, 1), (34342, 1), (34343, 1), (34345, 2), (34351, 1), (34354, 2), (34355, 2), (34357, 3), (34358, 3), (34359, 1), (34361, 2), (34363, 2), (34365, 1), (34366, 1), (34367, 1), (34369, 2), (34373, 3), (34374, 1), (34381, 1), (34382, 1), (34383, 1), (34390, 1), (34394, 2), (34397, 1), (34399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero172F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos172F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck172F

#print axioms MonskyCheck172F.sel_zero172F
#print axioms MonskyCheck172F.sel_pos172F
