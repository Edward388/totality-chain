/-
  bsd/MonskyCheck377F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 75201 ≤ n ≤ 75400, the lists of
  bsd/MonskyCheck377, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero377F   s₂(n) = 0 for every n in zeroList
    sel_pos377F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck377F
open MonskyCheck MonskyFast

def zeroList : List Nat := [75202, 75203, 75211, 75219, 75226, 75227, 75234, 75241, 75242, 75251, 75257, 75274, 75281, 75282, 75283, 75291, 75297, 75299, 75306, 75307, 75315, 75322, 75323, 75331, 75345, 75346, 75347, 75355, 75363, 75369, 75370, 75371, 75378, 75379, 75386, 75395]
def posList : List (Nat × Nat) := [(75201, 2), (75206, 1), (75207, 1), (75209, 2), (75210, 2), (75214, 1), (75217, 2), (75218, 2), (75221, 1), (75223, 1), (75229, 3), (75230, 1), (75233, 2), (75235, 2), (75237, 1), (75238, 1), (75239, 1), (75243, 2), (75245, 3), (75246, 1), (75247, 3), (75253, 1), (75254, 1), (75255, 1), (75259, 2), (75261, 1), (75263, 3), (75265, 2), (75266, 2), (75269, 1), (75270, 1), (75271, 3), (75273, 2), (75277, 1), (75278, 1), (75279, 1), (75286, 1), (75287, 3), (75289, 2), (75290, 2), (75293, 3), (75298, 2), (75301, 3), (75302, 1), (75305, 2), (75309, 1), (75310, 1), (75311, 1), (75314, 2), (75317, 1), (75318, 3), (75319, 1), (75326, 1), (75327, 1), (75329, 2), (75333, 1), (75334, 1), (75335, 1), (75337, 2), (75338, 2), (75341, 1), (75342, 1), (75343, 1), (75349, 1), (75351, 1), (75353, 2), (75354, 2), (75358, 1), (75359, 1), (75361, 2), (75365, 1), (75367, 1), (75373, 1), (75377, 2), (75381, 1), (75382, 1), (75385, 2), (75387, 2), (75389, 1), (75390, 1), (75391, 1), (75394, 2), (75397, 1), (75398, 1), (75399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero377F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos377F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck377F

#print axioms MonskyCheck377F.sel_zero377F
#print axioms MonskyCheck377F.sel_pos377F
