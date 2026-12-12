/-
  bsd/MonskyCheck97F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 19201 ≤ n ≤ 19400, the lists of
  bsd/MonskyCheck97, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero97F   s₂(n) = 0 for every n in zeroList
    sel_pos97F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck97F
open MonskyCheck MonskyFast

def zeroList : List Nat := [19201, 19209, 19210, 19211, 19217, 19218, 19219, 19226, 19234, 19235, 19243, 19258, 19259, 19267, 19274, 19281, 19290, 19291, 19307, 19315, 19322, 19330, 19331, 19338, 19339, 19347, 19353, 19354, 19361, 19371, 19379, 19387, 19393]
def posList : List (Nat × Nat) := [(19202, 2), (19203, 2), (19205, 1), (19207, 1), (19213, 1), (19214, 1), (19221, 1), (19222, 1), (19223, 1), (19227, 2), (19229, 1), (19230, 1), (19231, 1), (19237, 1), (19238, 1), (19241, 2), (19245, 1), (19246, 1), (19247, 1), (19249, 2), (19253, 3), (19254, 1), (19255, 1), (19261, 1), (19262, 1), (19263, 1), (19265, 2), (19270, 1), (19271, 3), (19273, 2), (19277, 3), (19279, 1), (19282, 2), (19283, 2), (19285, 1), (19286, 1), (19289, 2), (19293, 1), (19294, 1), (19295, 1), (19297, 2), (19298, 2), (19299, 2), (19301, 1), (19302, 3), (19303, 1), (19309, 1), (19310, 1), (19311, 1), (19313, 2), (19317, 1), (19318, 1), (19319, 1), (19326, 1), (19327, 1), (19329, 2), (19333, 1), (19334, 1), (19335, 1), (19337, 2), (19342, 1), (19345, 2), (19346, 4), (19349, 1), (19351, 1), (19357, 1), (19358, 1), (19362, 2), (19365, 1), (19366, 1), (19367, 1), (19369, 2), (19370, 2), (19373, 1), (19374, 1), (19378, 2), (19381, 1), (19382, 3), (19383, 1), (19385, 2), (19389, 1), (19390, 1), (19391, 1), (19394, 2), (19397, 1), (19398, 1), (19399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero97F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos97F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck97F

#print axioms MonskyCheck97F.sel_zero97F
#print axioms MonskyCheck97F.sel_pos97F
