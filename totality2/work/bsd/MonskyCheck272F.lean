/-
  bsd/MonskyCheck272F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 54201 ≤ n ≤ 54400, the lists of
  bsd/MonskyCheck272, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero272F   s₂(n) = 0 for every n in zeroList
    sel_pos272F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck272F
open MonskyCheck MonskyFast

def zeroList : List Nat := [54201, 54203, 54211, 54218, 54219, 54226, 54235, 54241, 54242, 54251, 54258, 54259, 54267, 54273, 54274, 54282, 54290, 54322, 54323, 54331, 54337, 54338, 54339, 54345, 54347, 54354, 54355, 54370, 54371, 54379, 54393, 54394]
def posList : List (Nat × Nat) := [(54202, 2), (54205, 1), (54206, 1), (54209, 2), (54210, 2), (54213, 1), (54214, 1), (54215, 1), (54217, 2), (54221, 1), (54222, 1), (54223, 1), (54227, 2), (54229, 1), (54230, 1), (54231, 1), (54233, 2), (54237, 1), (54238, 1), (54239, 1), (54245, 1), (54246, 1), (54247, 1), (54253, 1), (54254, 1), (54255, 1), (54257, 2), (54262, 1), (54263, 1), (54265, 2), (54266, 2), (54269, 1), (54271, 3), (54277, 1), (54278, 1), (54281, 2), (54283, 2), (54285, 1), (54286, 1), (54287, 1), (54291, 2), (54293, 1), (54294, 3), (54295, 1), (54298, 2), (54299, 2), (54301, 3), (54302, 1), (54303, 1), (54305, 2), (54307, 2), (54309, 1), (54310, 1), (54311, 1), (54313, 2), (54314, 2), (54317, 1), (54318, 1), (54319, 1), (54321, 2), (54326, 1), (54327, 1), (54330, 2), (54334, 1), (54335, 1), (54343, 1), (54346, 2), (54349, 1), (54353, 2), (54357, 1), (54358, 1), (54359, 1), (54361, 2), (54362, 2), (54363, 2), (54365, 1), (54366, 1), (54367, 1), (54373, 1), (54374, 1), (54377, 2), (54381, 1), (54382, 1), (54383, 3), (54385, 2), (54386, 2), (54389, 3), (54391, 1), (54395, 2), (54397, 1), (54398, 1), (54399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero272F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos272F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck272F

#print axioms MonskyCheck272F.sel_zero272F
#print axioms MonskyCheck272F.sel_pos272F
