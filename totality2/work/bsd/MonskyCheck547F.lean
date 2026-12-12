/-
  bsd/MonskyCheck547F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 109201 ≤ n ≤ 109400, the lists of
  bsd/MonskyCheck547, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero547F   s₂(n) = 0 for every n in zeroList
    sel_pos547F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck547F
open MonskyCheck MonskyFast

def zeroList : List Nat := [109209, 109210, 109211, 109218, 109219, 109226, 109235, 109241, 109243, 109257, 109258, 109266, 109267, 109282, 109283, 109290, 109291, 109307, 109315, 109322, 109329, 109331, 109338, 109353, 109354, 109362, 109363, 109369, 109370, 109379, 109385, 109387, 109393, 109394]
def posList : List (Nat × Nat) := [(109201, 2), (109202, 2), (109203, 2), (109205, 3), (109207, 1), (109213, 1), (109214, 1), (109217, 2), (109222, 1), (109223, 3), (109227, 2), (109229, 1), (109230, 1), (109231, 1), (109234, 2), (109237, 3), (109238, 1), (109239, 1), (109245, 1), (109246, 1), (109247, 1), (109249, 2), (109253, 1), (109254, 3), (109255, 1), (109259, 2), (109261, 3), (109262, 1), (109271, 3), (109273, 2), (109274, 2), (109277, 1), (109279, 1), (109281, 2), (109285, 1), (109286, 1), (109289, 2), (109293, 1), (109294, 1), (109295, 1), (109297, 2), (109298, 2), (109299, 2), (109301, 3), (109302, 3), (109303, 1), (109306, 2), (109309, 1), (109310, 1), (109311, 1), (109313, 2), (109317, 1), (109318, 1), (109321, 2), (109326, 1), (109327, 1), (109333, 1), (109334, 1), (109335, 1), (109337, 2), (109339, 2), (109342, 3), (109345, 2), (109346, 2), (109347, 2), (109349, 1), (109351, 1), (109355, 2), (109357, 1), (109358, 1), (109361, 2), (109365, 1), (109366, 1), (109367, 1), (109371, 2), (109373, 1), (109374, 1), (109378, 4), (109381, 3), (109382, 1), (109389, 3), (109390, 1), (109391, 1), (109397, 1), (109398, 1), (109399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero547F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos547F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck547F

#print axioms MonskyCheck547F.sel_zero547F
#print axioms MonskyCheck547F.sel_pos547F
