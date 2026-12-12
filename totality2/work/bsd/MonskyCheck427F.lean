/-
  bsd/MonskyCheck427F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 85201 ≤ n ≤ 85400, the lists of
  bsd/MonskyCheck427, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero427F   s₂(n) = 0 for every n in zeroList
    sel_pos427F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck427F
open MonskyCheck MonskyFast

def zeroList : List Nat := [85202, 85209, 85219, 85227, 85233, 85234, 85235, 85243, 85249, 85259, 85267, 85290, 85299, 85306, 85315, 85322, 85323, 85330, 85331, 85346, 85354, 85355, 85363, 85370, 85379, 85387, 85393, 85395]
def posList : List (Nat × Nat) := [(85201, 2), (85205, 3), (85206, 1), (85207, 1), (85210, 2), (85213, 1), (85214, 3), (85215, 1), (85217, 2), (85218, 2), (85222, 1), (85223, 1), (85226, 2), (85229, 1), (85231, 1), (85237, 1), (85238, 1), (85241, 2), (85242, 2), (85245, 1), (85246, 1), (85247, 1), (85251, 2), (85253, 1), (85254, 1), (85258, 2), (85261, 1), (85262, 3), (85263, 3), (85265, 2), (85269, 1), (85270, 1), (85271, 1), (85273, 2), (85274, 2), (85277, 1), (85278, 1), (85279, 1), (85281, 2), (85282, 2), (85283, 2), (85285, 1), (85286, 1), (85287, 1), (85289, 2), (85294, 1), (85295, 1), (85297, 2), (85298, 2), (85301, 3), (85303, 1), (85307, 2), (85310, 1), (85313, 2), (85314, 2), (85317, 1), (85318, 1), (85319, 1), (85321, 4), (85326, 1), (85327, 1), (85333, 1), (85334, 1), (85335, 3), (85337, 2), (85339, 2), (85341, 1), (85342, 1), (85343, 3), (85349, 1), (85351, 1), (85353, 2), (85357, 1), (85359, 1), (85361, 2), (85362, 2), (85366, 1), (85367, 1), (85369, 2), (85371, 2), (85373, 1), (85377, 2), (85378, 2), (85381, 1), (85382, 3), (85385, 2), (85386, 2), (85389, 1), (85390, 1), (85391, 3), (85394, 2), (85397, 3), (85398, 1), (85399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero427F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos427F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck427F

#print axioms MonskyCheck427F.sel_zero427F
#print axioms MonskyCheck427F.sel_pos427F
