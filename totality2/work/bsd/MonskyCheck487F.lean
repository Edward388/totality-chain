/-
  bsd/MonskyCheck487F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 97201 ≤ n ≤ 97400, the lists of
  bsd/MonskyCheck487, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero487F   s₂(n) = 0 for every n in zeroList
    sel_pos487F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck487F
open MonskyCheck MonskyFast

def zeroList : List Nat := [97202, 97211, 97217, 97219, 97226, 97233, 97234, 97235, 97242, 97258, 97259, 97266, 97267, 97273, 97274, 97283, 97291, 97306, 97307, 97315, 97322, 97323, 97329, 97330, 97337, 97354, 97361, 97377, 97378, 97379, 97386, 97387, 97394, 97395]
def posList : List (Nat × Nat) := [(97201, 2), (97203, 2), (97205, 3), (97206, 1), (97207, 1), (97210, 2), (97213, 1), (97214, 1), (97215, 3), (97221, 1), (97222, 1), (97223, 1), (97229, 1), (97230, 1), (97231, 1), (97237, 1), (97238, 1), (97239, 1), (97241, 2), (97243, 2), (97246, 1), (97247, 1), (97249, 2), (97251, 2), (97253, 1), (97255, 1), (97257, 2), (97261, 1), (97262, 1), (97269, 1), (97270, 1), (97271, 1), (97277, 3), (97278, 1), (97279, 1), (97282, 2), (97285, 1), (97286, 1), (97287, 1), (97289, 2), (97293, 1), (97294, 1), (97295, 1), (97297, 2), (97298, 2), (97301, 1), (97302, 1), (97303, 1), (97305, 2), (97309, 1), (97310, 1), (97311, 1), (97313, 2), (97318, 1), (97319, 1), (97321, 2), (97327, 1), (97331, 2), (97333, 1), (97334, 3), (97338, 2), (97339, 2), (97341, 1), (97342, 1), (97343, 3), (97345, 2), (97346, 2), (97347, 2), (97349, 1), (97351, 1), (97355, 2), (97357, 3), (97358, 1), (97359, 1), (97365, 1), (97366, 1), (97367, 1), (97369, 2), (97370, 2), (97373, 1), (97374, 1), (97381, 1), (97382, 1), (97383, 1), (97385, 2), (97390, 1), (97391, 3), (97397, 1), (97399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero487F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos487F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck487F

#print axioms MonskyCheck487F.sel_zero487F
#print axioms MonskyCheck487F.sel_pos487F
