/-
  bsd/MonskyCheck447F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 89201 ≤ n ≤ 89400, the lists of
  bsd/MonskyCheck447, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero447F   s₂(n) = 0 for every n in zeroList
    sel_pos447F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck447F
open MonskyCheck MonskyFast

def zeroList : List Nat := [89202, 89203, 89210, 89211, 89227, 89241, 89242, 89243, 89251, 89259, 89299, 89315, 89321, 89322, 89323, 89330, 89331, 89339, 89345, 89346, 89353, 89355, 89362, 89363, 89371, 89377, 89378, 89385, 89387, 89394]
def posList : List (Nat × Nat) := [(89201, 2), (89205, 1), (89206, 1), (89207, 1), (89209, 2), (89213, 1), (89214, 1), (89215, 1), (89218, 2), (89219, 2), (89221, 1), (89222, 1), (89223, 1), (89230, 1), (89231, 1), (89233, 2), (89234, 2), (89237, 1), (89238, 3), (89239, 1), (89245, 1), (89246, 1), (89247, 1), (89249, 2), (89254, 3), (89255, 1), (89257, 2), (89258, 2), (89261, 1), (89263, 1), (89265, 2), (89266, 2), (89267, 2), (89269, 1), (89270, 1), (89273, 2), (89274, 2), (89277, 1), (89279, 3), (89281, 2), (89282, 2), (89283, 2), (89285, 1), (89286, 3), (89287, 1), (89290, 2), (89291, 2), (89293, 1), (89294, 1), (89295, 1), (89297, 2), (89302, 1), (89303, 1), (89305, 2), (89306, 2), (89309, 3), (89310, 1), (89311, 1), (89313, 2), (89314, 2), (89317, 1), (89318, 1), (89319, 1), (89326, 1), (89329, 2), (89333, 1), (89335, 1), (89337, 2), (89338, 2), (89341, 1), (89342, 1), (89347, 2), (89349, 1), (89351, 3), (89354, 2), (89357, 1), (89358, 1), (89359, 1), (89365, 3), (89366, 1), (89367, 1), (89369, 2), (89374, 1), (89381, 1), (89382, 1), (89386, 2), (89389, 1), (89390, 1), (89391, 1), (89393, 2), (89395, 2), (89398, 1), (89399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero447F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos447F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck447F

#print axioms MonskyCheck447F.sel_zero447F
#print axioms MonskyCheck447F.sel_pos447F
