/-
  bsd/MonskyCheck182F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 36201 ≤ n ≤ 36400, the lists of
  bsd/MonskyCheck182, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero182F   s₂(n) = 0 for every n in zeroList
    sel_pos182F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck182F
open MonskyCheck MonskyFast

def zeroList : List Nat := [36202, 36203, 36226, 36227, 36233, 36235, 36249, 36251, 36258, 36266, 36289, 36290, 36298, 36299, 36307, 36321, 36330, 36339, 36345, 36347, 36354, 36362, 36370, 36377, 36379, 36385, 36394]
def posList : List (Nat × Nat) := [(36201, 2), (36205, 1), (36206, 1), (36209, 2), (36210, 2), (36213, 1), (36214, 1), (36215, 1), (36217, 2), (36218, 2), (36219, 2), (36221, 1), (36222, 1), (36223, 1), (36229, 1), (36230, 1), (36231, 1), (36237, 1), (36238, 1), (36239, 3), (36241, 2), (36242, 2), (36245, 1), (36246, 1), (36247, 1), (36253, 1), (36254, 1), (36255, 1), (36257, 2), (36259, 2), (36262, 1), (36263, 1), (36265, 2), (36267, 2), (36269, 1), (36271, 1), (36273, 2), (36274, 2), (36277, 1), (36278, 1), (36281, 2), (36282, 2), (36283, 2), (36285, 1), (36286, 1), (36287, 1), (36291, 2), (36293, 1), (36294, 3), (36295, 3), (36301, 1), (36302, 1), (36303, 1), (36305, 2), (36310, 1), (36311, 1), (36313, 2), (36314, 2), (36317, 1), (36318, 1), (36319, 1), (36322, 2), (36323, 2), (36326, 3), (36327, 1), (36329, 2), (36331, 2), (36334, 1), (36337, 2), (36338, 2), (36341, 1), (36343, 1), (36346, 2), (36349, 1), (36353, 2), (36355, 2), (36357, 1), (36359, 1), (36361, 2), (36363, 2), (36365, 1), (36366, 3), (36367, 1), (36371, 2), (36373, 1), (36374, 1), (36381, 1), (36382, 1), (36383, 1), (36386, 2), (36389, 1), (36390, 1), (36391, 3), (36393, 2), (36395, 2), (36397, 3), (36398, 1), (36399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero182F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos182F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck182F

#print axioms MonskyCheck182F.sel_zero182F
#print axioms MonskyCheck182F.sel_pos182F
