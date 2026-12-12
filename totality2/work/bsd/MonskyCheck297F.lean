/-
  bsd/MonskyCheck297F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 59201 ≤ n ≤ 59400, the lists of
  bsd/MonskyCheck297, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero297F   s₂(n) = 0 for every n in zeroList
    sel_pos297F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck297F
open MonskyCheck MonskyFast

def zeroList : List Nat := [59217, 59218, 59219, 59226, 59227, 59242, 59243, 59249, 59251, 59257, 59258, 59267, 59289, 59298, 59306, 59307, 59315, 59330, 59338, 59347, 59353, 59361, 59362, 59363, 59378, 59379, 59387, 59395]
def posList : List (Nat × Nat) := [(59201, 2), (59203, 2), (59205, 1), (59206, 1), (59207, 1), (59209, 2), (59210, 2), (59213, 1), (59214, 1), (59215, 3), (59221, 1), (59222, 1), (59223, 1), (59230, 1), (59231, 1), (59233, 2), (59234, 2), (59235, 2), (59237, 3), (59239, 1), (59246, 1), (59253, 1), (59254, 1), (59255, 1), (59259, 2), (59261, 1), (59262, 1), (59263, 1), (59266, 2), (59269, 1), (59270, 1), (59271, 1), (59273, 2), (59277, 1), (59278, 1), (59279, 1), (59281, 2), (59282, 2), (59285, 1), (59286, 3), (59287, 1), (59291, 2), (59293, 1), (59294, 3), (59295, 1), (59297, 2), (59299, 2), (59302, 1), (59303, 1), (59305, 2), (59309, 1), (59311, 1), (59313, 2), (59314, 2), (59317, 1), (59318, 1), (59321, 4), (59322, 2), (59323, 2), (59326, 1), (59327, 1), (59329, 2), (59331, 2), (59333, 1), (59334, 1), (59335, 1), (59341, 1), (59342, 1), (59343, 1), (59345, 2), (59349, 1), (59351, 1), (59354, 2), (59357, 1), (59358, 1), (59359, 1), (59365, 1), (59366, 1), (59367, 1), (59369, 2), (59370, 2), (59371, 2), (59374, 1), (59377, 2), (59381, 1), (59383, 1), (59385, 2), (59386, 2), (59389, 1), (59390, 1), (59393, 2), (59394, 2), (59397, 1), (59398, 3), (59399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero297F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos297F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck297F

#print axioms MonskyCheck297F.sel_zero297F
#print axioms MonskyCheck297F.sel_pos297F
