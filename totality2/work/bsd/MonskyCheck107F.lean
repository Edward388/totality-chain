/-
  bsd/MonskyCheck107F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 21201 ≤ n ≤ 21400, the lists of
  bsd/MonskyCheck107, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero107F   s₂(n) = 0 for every n in zeroList
    sel_pos107F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck107F
open MonskyCheck MonskyFast

def zeroList : List Nat := [21201, 21210, 21211, 21219, 21226, 21227, 21234, 21235, 21241, 21242, 21259, 21273, 21282, 21283, 21291, 21297, 21306, 21307, 21323, 21331, 21337, 21338, 21345, 21346, 21347, 21353, 21354, 21362, 21363, 21370, 21379, 21394]
def posList : List (Nat × Nat) := [(21202, 2), (21203, 2), (21205, 3), (21206, 1), (21207, 1), (21209, 2), (21214, 1), (21215, 1), (21221, 1), (21223, 1), (21229, 1), (21230, 1), (21233, 4), (21237, 1), (21238, 1), (21239, 1), (21243, 4), (21245, 1), (21246, 1), (21247, 1), (21251, 2), (21253, 1), (21254, 1), (21255, 1), (21257, 2), (21261, 1), (21262, 1), (21263, 1), (21265, 2), (21269, 1), (21270, 1), (21271, 1), (21274, 2), (21277, 1), (21278, 1), (21279, 1), (21281, 2), (21286, 1), (21287, 1), (21289, 2), (21290, 2), (21293, 1), (21295, 1), (21298, 2), (21301, 1), (21302, 1), (21305, 2), (21309, 1), (21310, 1), (21311, 1), (21313, 2), (21314, 2), (21317, 1), (21318, 1), (21319, 1), (21322, 2), (21326, 1), (21327, 1), (21329, 2), (21333, 1), (21334, 1), (21335, 1), (21341, 1), (21342, 1), (21343, 3), (21349, 1), (21351, 1), (21355, 2), (21358, 1), (21359, 1), (21361, 2), (21365, 1), (21367, 3), (21369, 2), (21371, 2), (21373, 1), (21374, 1), (21377, 2), (21378, 2), (21381, 1), (21382, 1), (21383, 1), (21385, 2), (21387, 2), (21389, 3), (21390, 1), (21391, 1), (21395, 2), (21397, 1), (21398, 1), (21399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero107F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos107F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck107F

#print axioms MonskyCheck107F.sel_zero107F
#print axioms MonskyCheck107F.sel_pos107F
