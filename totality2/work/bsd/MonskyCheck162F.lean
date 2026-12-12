/-
  bsd/MonskyCheck162F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 32201 ≤ n ≤ 32400, the lists of
  bsd/MonskyCheck162, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero162F   s₂(n) = 0 for every n in zeroList
    sel_pos162F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck162F
open MonskyCheck MonskyFast

def zeroList : List Nat := [32203, 32210, 32217, 32218, 32219, 32226, 32227, 32234, 32235, 32241, 32251, 32266, 32273, 32281, 32282, 32289, 32290, 32298, 32299, 32305, 32306, 32313, 32314, 32315, 32322, 32323, 32329, 32339, 32361, 32363, 32370, 32371, 32378, 32387]
def posList : List (Nat × Nat) := [(32201, 2), (32205, 1), (32206, 1), (32207, 1), (32209, 2), (32213, 1), (32214, 1), (32215, 1), (32221, 1), (32222, 1), (32223, 1), (32230, 1), (32231, 1), (32233, 2), (32237, 1), (32239, 3), (32243, 2), (32245, 3), (32246, 1), (32249, 2), (32253, 1), (32254, 1), (32255, 1), (32257, 2), (32259, 2), (32261, 1), (32262, 1), (32263, 1), (32267, 2), (32270, 1), (32271, 1), (32277, 1), (32278, 1), (32285, 1), (32286, 1), (32287, 1), (32293, 1), (32294, 3), (32295, 1), (32297, 2), (32302, 3), (32303, 1), (32309, 1), (32311, 1), (32317, 1), (32318, 3), (32321, 2), (32326, 1), (32327, 1), (32330, 2), (32331, 2), (32333, 3), (32334, 1), (32335, 1), (32338, 2), (32341, 1), (32342, 1), (32343, 1), (32345, 2), (32347, 2), (32349, 1), (32351, 1), (32353, 2), (32354, 2), (32357, 1), (32358, 1), (32359, 1), (32362, 2), (32365, 1), (32366, 1), (32367, 1), (32369, 2), (32374, 1), (32377, 2), (32379, 2), (32381, 1), (32383, 1), (32385, 2), (32386, 2), (32390, 1), (32393, 2), (32394, 2), (32395, 2), (32397, 1), (32398, 3), (32399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero162F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos162F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck162F

#print axioms MonskyCheck162F.sel_zero162F
#print axioms MonskyCheck162F.sel_pos162F
