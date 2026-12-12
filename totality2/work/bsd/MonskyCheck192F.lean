/-
  bsd/MonskyCheck192F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 38201 ≤ n ≤ 38400, the lists of
  bsd/MonskyCheck192, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero192F   s₂(n) = 0 for every n in zeroList
    sel_pos192F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck192F
open MonskyCheck MonskyFast

def zeroList : List Nat := [38202, 38203, 38209, 38210, 38217, 38219, 38235, 38251, 38257, 38258, 38267, 38274, 38282, 38289, 38290, 38298, 38299, 38305, 38306, 38314, 38323, 38330, 38337, 38338, 38339, 38346, 38355, 38361, 38362, 38370, 38371, 38378, 38379, 38395]
def posList : List (Nat × Nat) := [(38201, 2), (38206, 1), (38207, 1), (38211, 2), (38213, 1), (38215, 1), (38218, 2), (38221, 3), (38222, 1), (38226, 2), (38227, 2), (38229, 1), (38230, 1), (38231, 1), (38233, 2), (38234, 2), (38237, 1), (38238, 1), (38239, 1), (38242, 2), (38243, 2), (38245, 3), (38246, 1), (38247, 1), (38249, 2), (38253, 1), (38254, 3), (38255, 1), (38261, 1), (38262, 1), (38263, 1), (38265, 2), (38270, 1), (38271, 1), (38273, 2), (38278, 1), (38279, 1), (38281, 2), (38283, 2), (38285, 1), (38287, 1), (38293, 1), (38294, 3), (38297, 2), (38301, 1), (38302, 1), (38303, 1), (38309, 3), (38310, 1), (38311, 1), (38315, 2), (38317, 1), (38319, 3), (38321, 2), (38326, 1), (38327, 1), (38329, 2), (38333, 1), (38334, 1), (38335, 1), (38341, 1), (38342, 1), (38343, 1), (38345, 2), (38347, 2), (38351, 1), (38353, 2), (38354, 2), (38359, 1), (38365, 1), (38366, 1), (38369, 2), (38373, 1), (38374, 1), (38377, 2), (38381, 1), (38382, 1), (38383, 1), (38386, 2), (38387, 2), (38389, 1), (38390, 1), (38391, 1), (38393, 2), (38397, 1), (38398, 1), (38399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero192F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos192F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck192F

#print axioms MonskyCheck192F.sel_zero192F
#print axioms MonskyCheck192F.sel_pos192F
