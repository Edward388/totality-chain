/-
  bsd/MonskyCheck77F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 15201 ≤ n ≤ 15400, the lists of
  bsd/MonskyCheck77, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero77F   s₂(n) = 0 for every n in zeroList
    sel_pos77F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck77F
open MonskyCheck MonskyFast

def zeroList : List Nat := [15202, 15203, 15209, 15211, 15227, 15234, 15235, 15242, 15243, 15251, 15257, 15259, 15274, 15283, 15290, 15297, 15299, 15306, 15307, 15314, 15321, 15322, 15323, 15330, 15331, 15338, 15355, 15369, 15370, 15393, 15394]
def posList : List (Nat × Nat) := [(15205, 3), (15206, 1), (15207, 1), (15213, 1), (15214, 1), (15215, 1), (15217, 2), (15218, 2), (15221, 1), (15222, 3), (15223, 1), (15226, 2), (15229, 1), (15230, 1), (15231, 1), (15233, 2), (15238, 1), (15241, 2), (15245, 3), (15247, 1), (15249, 2), (15253, 1), (15254, 1), (15258, 2), (15261, 1), (15262, 1), (15263, 1), (15265, 2), (15266, 2), (15267, 2), (15269, 1), (15270, 1), (15271, 1), (15277, 1), (15278, 1), (15279, 1), (15281, 2), (15285, 1), (15286, 1), (15287, 1), (15289, 2), (15293, 3), (15294, 1), (15295, 1), (15298, 2), (15301, 1), (15302, 1), (15303, 1), (15305, 2), (15310, 1), (15311, 1), (15313, 2), (15315, 2), (15319, 1), (15326, 3), (15329, 2), (15333, 1), (15334, 1), (15335, 1), (15339, 2), (15342, 1), (15343, 1), (15346, 2), (15347, 2), (15349, 1), (15351, 1), (15353, 2), (15357, 1), (15358, 1), (15359, 1), (15361, 2), (15362, 2), (15365, 1), (15366, 1), (15371, 2), (15373, 1), (15374, 1), (15377, 2), (15378, 2), (15382, 1), (15383, 1), (15385, 2), (15387, 2), (15389, 1), (15391, 1), (15395, 2), (15397, 3), (15398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero77F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos77F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck77F

#print axioms MonskyCheck77F.sel_zero77F
#print axioms MonskyCheck77F.sel_pos77F
