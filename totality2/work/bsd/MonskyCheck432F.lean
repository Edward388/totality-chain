/-
  bsd/MonskyCheck432F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 86201 ≤ n ≤ 86400, the lists of
  bsd/MonskyCheck432, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero432F   s₂(n) = 0 for every n in zeroList
    sel_pos432F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck432F
open MonskyCheck MonskyFast

def zeroList : List Nat := [86203, 86210, 86218, 86226, 86234, 86242, 86243, 86266, 86267, 86282, 86290, 86291, 86298, 86299, 86306, 86313, 86322, 86323, 86329, 86345, 86347, 86361, 86362, 86371, 86378, 86379, 86393, 86395]
def posList : List (Nat × Nat) := [(86201, 2), (86205, 1), (86206, 1), (86207, 1), (86209, 2), (86213, 1), (86214, 1), (86215, 3), (86217, 2), (86219, 4), (86221, 1), (86222, 1), (86223, 1), (86230, 1), (86231, 1), (86233, 2), (86235, 2), (86237, 1), (86239, 1), (86241, 2), (86245, 1), (86246, 1), (86249, 2), (86251, 2), (86253, 1), (86254, 1), (86255, 1), (86257, 2), (86258, 2), (86259, 2), (86261, 1), (86262, 1), (86263, 1), (86269, 1), (86270, 1), (86271, 1), (86277, 1), (86278, 1), (86281, 2), (86285, 1), (86286, 1), (86287, 1), (86293, 1), (86294, 1), (86295, 1), (86297, 2), (86302, 1), (86303, 3), (86305, 2), (86307, 2), (86309, 1), (86311, 1), (86314, 2), (86315, 2), (86317, 1), (86318, 1), (86321, 2), (86326, 1), (86327, 1), (86330, 2), (86331, 2), (86333, 1), (86334, 1), (86335, 1), (86339, 2), (86341, 1), (86342, 1), (86343, 1), (86349, 1), (86351, 1), (86353, 2), (86354, 2), (86357, 1), (86358, 1), (86363, 2), (86365, 1), (86366, 3), (86367, 1), (86369, 2), (86370, 2), (86374, 1), (86377, 4), (86381, 1), (86383, 1), (86385, 2), (86386, 2), (86389, 1), (86390, 1), (86397, 1), (86398, 1), (86399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero432F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos432F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck432F

#print axioms MonskyCheck432F.sel_zero432F
#print axioms MonskyCheck432F.sel_pos432F
