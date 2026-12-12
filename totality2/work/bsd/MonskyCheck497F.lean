/-
  bsd/MonskyCheck497F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 99201 ≤ n ≤ 99400, the lists of
  bsd/MonskyCheck497, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero497F   s₂(n) = 0 for every n in zeroList
    sel_pos497F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck497F
open MonskyCheck MonskyFast

def zeroList : List Nat := [99209, 99210, 99211, 99218, 99226, 99227, 99249, 99251, 99259, 99267, 99273, 99281, 99282, 99283, 99298, 99299, 99307, 99313, 99321, 99330, 99331, 99338, 99339, 99346, 99347, 99354, 99361, 99363, 99370, 99371, 99385, 99395]
def posList : List (Nat × Nat) := [(99201, 2), (99202, 4), (99205, 3), (99206, 1), (99213, 1), (99214, 3), (99215, 1), (99217, 2), (99219, 2), (99221, 3), (99222, 3), (99223, 1), (99229, 1), (99230, 1), (99231, 3), (99233, 2), (99235, 2), (99237, 1), (99239, 3), (99241, 2), (99242, 2), (99245, 1), (99246, 1), (99247, 1), (99253, 1), (99254, 1), (99255, 3), (99257, 2), (99258, 2), (99262, 3), (99263, 3), (99265, 2), (99266, 2), (99269, 1), (99271, 1), (99277, 1), (99278, 1), (99285, 1), (99286, 3), (99287, 1), (99289, 2), (99290, 2), (99291, 2), (99293, 1), (99294, 1), (99295, 1), (99301, 1), (99302, 1), (99303, 1), (99305, 2), (99309, 3), (99310, 1), (99311, 1), (99314, 2), (99317, 1), (99318, 1), (99319, 1), (99322, 2), (99326, 1), (99327, 1), (99329, 2), (99334, 1), (99335, 1), (99337, 2), (99343, 3), (99345, 2), (99349, 1), (99353, 2), (99355, 2), (99357, 1), (99358, 1), (99359, 1), (99362, 2), (99365, 3), (99366, 3), (99367, 1), (99373, 1), (99374, 1), (99377, 2), (99379, 2), (99381, 1), (99382, 1), (99383, 1), (99386, 2), (99389, 1), (99390, 1), (99391, 1), (99393, 2), (99394, 2), (99397, 1), (99398, 1), (99399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero497F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos497F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck497F

#print axioms MonskyCheck497F.sel_zero497F
#print axioms MonskyCheck497F.sel_pos497F
