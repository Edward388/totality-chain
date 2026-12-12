/-
  bsd/MonskyCheck652F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 130201 ≤ n ≤ 130400, the lists of
  bsd/MonskyCheck652, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero652F   s₂(n) = 0 for every n in zeroList
    sel_pos652F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck652F
open MonskyCheck MonskyFast

def zeroList : List Nat := [130202, 130209, 130210, 130211, 130227, 130233, 130243, 130251, 130259, 130267, 130274, 130281, 130282, 130298, 130306, 130307, 130314, 130330, 130346, 130353, 130361, 130362, 130363, 130370, 130371, 130377, 130378, 130379, 130386, 130387, 130393, 130394, 130395]
def posList : List (Nat × Nat) := [(130201, 2), (130205, 3), (130206, 1), (130207, 1), (130213, 1), (130214, 1), (130215, 1), (130217, 2), (130218, 2), (130219, 2), (130222, 1), (130223, 1), (130226, 2), (130229, 1), (130231, 3), (130234, 2), (130237, 1), (130238, 1), (130241, 2), (130245, 1), (130246, 1), (130247, 1), (130249, 4), (130253, 1), (130254, 1), (130255, 3), (130258, 2), (130261, 1), (130262, 1), (130263, 1), (130265, 2), (130269, 1), (130270, 1), (130271, 1), (130273, 2), (130277, 1), (130278, 1), (130279, 1), (130283, 2), (130285, 1), (130286, 1), (130287, 1), (130289, 2), (130290, 2), (130294, 1), (130295, 1), (130297, 2), (130301, 3), (130303, 1), (130305, 2), (130309, 1), (130310, 1), (130313, 2), (130315, 2), (130318, 3), (130319, 3), (130322, 4), (130323, 2), (130326, 1), (130327, 1), (130333, 1), (130334, 1), (130335, 3), (130337, 2), (130341, 1), (130342, 1), (130343, 1), (130345, 2), (130349, 1), (130351, 1), (130354, 2), (130357, 1), (130358, 1), (130359, 1), (130366, 1), (130367, 1), (130369, 2), (130373, 3), (130381, 3), (130382, 1), (130385, 2), (130390, 1), (130391, 1), (130397, 1), (130398, 1), (130399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero652F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos652F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck652F

#print axioms MonskyCheck652F.sel_zero652F
#print axioms MonskyCheck652F.sel_pos652F
