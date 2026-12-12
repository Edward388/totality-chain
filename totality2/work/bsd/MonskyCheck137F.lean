/-
  bsd/MonskyCheck137F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 27201 ≤ n ≤ 27400, the lists of
  bsd/MonskyCheck137, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero137F   s₂(n) = 0 for every n in zeroList
    sel_pos137F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck137F
open MonskyCheck MonskyFast

def zeroList : List Nat := [27201, 27210, 27211, 27219, 27226, 27227, 27242, 27251, 27259, 27273, 27282, 27283, 27291, 27299, 27305, 27321, 27322, 27331, 27338, 27345, 27371, 27379, 27386]
def posList : List (Nat × Nat) := [(27202, 2), (27203, 2), (27205, 3), (27206, 1), (27213, 1), (27214, 1), (27215, 1), (27217, 2), (27218, 2), (27221, 1), (27222, 1), (27223, 3), (27229, 3), (27230, 1), (27231, 3), (27233, 4), (27235, 2), (27237, 3), (27238, 1), (27239, 1), (27241, 2), (27245, 3), (27246, 1), (27247, 1), (27249, 2), (27253, 1), (27254, 1), (27255, 1), (27257, 2), (27258, 2), (27262, 1), (27263, 1), (27265, 2), (27266, 2), (27267, 2), (27269, 1), (27271, 1), (27274, 2), (27277, 1), (27278, 3), (27281, 2), (27285, 1), (27286, 1), (27287, 1), (27289, 2), (27290, 2), (27294, 1), (27295, 1), (27298, 2), (27301, 1), (27302, 1), (27303, 1), (27307, 2), (27309, 1), (27310, 1), (27311, 1), (27313, 2), (27314, 2), (27317, 1), (27318, 1), (27319, 3), (27323, 2), (27326, 1), (27327, 1), (27329, 2), (27330, 2), (27334, 1), (27335, 1), (27337, 2), (27339, 2), (27341, 1), (27343, 1), (27347, 2), (27349, 1), (27353, 2), (27354, 4), (27355, 2), (27357, 1), (27358, 1), (27359, 1), (27361, 2), (27362, 2), (27363, 2), (27365, 1), (27366, 3), (27367, 1), (27370, 2), (27373, 1), (27374, 1), (27377, 2), (27381, 1), (27382, 1), (27383, 1), (27385, 2), (27389, 3), (27390, 1), (27393, 2), (27394, 2), (27395, 2), (27397, 1), (27398, 1), (27399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero137F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos137F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck137F

#print axioms MonskyCheck137F.sel_zero137F
#print axioms MonskyCheck137F.sel_pos137F
