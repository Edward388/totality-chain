/-
  bsd/MonskyCheck362F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 72201 ≤ n ≤ 72400, the lists of
  bsd/MonskyCheck362, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero362F   s₂(n) = 0 for every n in zeroList
    sel_pos362F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck362F
open MonskyCheck MonskyFast

def zeroList : List Nat := [72202, 72209, 72210, 72211, 72218, 72219, 72227, 72235, 72249, 72251, 72257, 72258, 72259, 72266, 72267, 72273, 72281, 72282, 72290, 72298, 72299, 72307, 72314, 72321, 72339, 72346, 72347, 72362, 72370, 72371, 72379, 72393, 72394]
def posList : List (Nat × Nat) := [(72201, 2), (72203, 2), (72205, 1), (72206, 3), (72213, 1), (72214, 1), (72215, 1), (72217, 2), (72221, 1), (72222, 1), (72223, 1), (72229, 1), (72230, 1), (72231, 1), (72233, 2), (72238, 1), (72239, 1), (72241, 2), (72242, 4), (72245, 3), (72246, 1), (72247, 1), (72253, 1), (72254, 1), (72255, 1), (72262, 1), (72263, 3), (72265, 2), (72269, 1), (72271, 1), (72274, 2), (72277, 1), (72278, 1), (72285, 1), (72286, 3), (72287, 1), (72289, 4), (72291, 2), (72293, 1), (72294, 3), (72295, 3), (72301, 1), (72302, 1), (72303, 1), (72305, 2), (72309, 1), (72310, 1), (72311, 3), (72313, 2), (72317, 1), (72318, 1), (72319, 1), (72322, 2), (72323, 2), (72327, 1), (72329, 2), (72330, 2), (72331, 2), (72334, 1), (72335, 3), (72337, 2), (72338, 2), (72341, 1), (72343, 1), (72345, 2), (72349, 1), (72353, 2), (72354, 2), (72355, 2), (72357, 1), (72359, 1), (72363, 2), (72365, 3), (72366, 1), (72367, 1), (72374, 1), (72377, 2), (72381, 1), (72382, 1), (72383, 1), (72385, 2), (72386, 4), (72389, 1), (72390, 1), (72391, 1), (72395, 2), (72397, 1), (72398, 1), (72399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero362F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos362F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck362F

#print axioms MonskyCheck362F.sel_zero362F
#print axioms MonskyCheck362F.sel_pos362F
