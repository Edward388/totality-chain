/-
  bsd/MonskyCheck282F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 56201 ≤ n ≤ 56400, the lists of
  bsd/MonskyCheck282, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero282F   s₂(n) = 0 for every n in zeroList
    sel_pos282F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck282F
open MonskyCheck MonskyFast

def zeroList : List Nat := [56201, 56202, 56210, 56211, 56217, 56218, 56226, 56235, 56242, 56251, 56267, 56274, 56282, 56290, 56291, 56297, 56298, 56299, 56315, 56323, 56329, 56339, 56346, 56353, 56354, 56361, 56362, 56363, 56370, 56371, 56387]
def posList : List (Nat × Nat) := [(56206, 1), (56207, 1), (56209, 2), (56213, 1), (56215, 1), (56219, 2), (56221, 1), (56222, 1), (56227, 2), (56229, 1), (56230, 1), (56231, 3), (56233, 2), (56234, 2), (56237, 1), (56238, 1), (56239, 1), (56243, 2), (56245, 1), (56246, 1), (56247, 1), (56249, 2), (56253, 1), (56254, 1), (56255, 1), (56257, 2), (56258, 2), (56261, 1), (56262, 1), (56263, 1), (56266, 2), (56269, 1), (56270, 1), (56271, 1), (56273, 2), (56278, 1), (56279, 3), (56281, 2), (56283, 2), (56285, 1), (56287, 1), (56289, 2), (56293, 3), (56294, 1), (56302, 1), (56303, 1), (56305, 2), (56306, 2), (56309, 1), (56310, 1), (56311, 1), (56314, 2), (56317, 1), (56318, 1), (56319, 1), (56321, 4), (56326, 1), (56327, 3), (56330, 2), (56333, 1), (56334, 1), (56335, 1), (56337, 2), (56338, 4), (56341, 1), (56342, 1), (56343, 1), (56345, 2), (56351, 1), (56357, 1), (56359, 1), (56365, 1), (56366, 1), (56369, 2), (56373, 1), (56374, 1), (56377, 2), (56378, 2), (56379, 2), (56381, 1), (56382, 1), (56383, 1), (56389, 1), (56390, 1), (56391, 1), (56393, 2), (56395, 2), (56397, 1), (56398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero282F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos282F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck282F

#print axioms MonskyCheck282F.sel_zero282F
#print axioms MonskyCheck282F.sel_pos282F
