/-
  bsd/MonskyCheck47F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 9201 ≤ n ≤ 9400, the lists of
  bsd/MonskyCheck47, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero47F   s₂(n) = 0 for every n in zeroList
    sel_pos47F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck47F
open MonskyCheck MonskyFast

def zeroList : List Nat := [9201, 9202, 9203, 9210, 9211, 9218, 9227, 9235, 9242, 9249, 9258, 9267, 9274, 9282, 9283, 9291, 9299, 9307, 9313, 9321, 9322, 9323, 9329, 9331, 9361, 9370, 9371, 9394]
def posList : List (Nat × Nat) := [(9205, 1), (9206, 1), (9209, 2), (9213, 1), (9214, 3), (9215, 1), (9217, 2), (9219, 2), (9221, 1), (9222, 1), (9223, 1), (9226, 2), (9229, 1), (9230, 1), (9231, 1), (9233, 2), (9237, 1), (9238, 1), (9239, 1), (9241, 2), (9246, 1), (9247, 1), (9253, 1), (9254, 1), (9255, 1), (9257, 2), (9259, 2), (9262, 1), (9263, 1), (9265, 2), (9266, 4), (9269, 1), (9271, 3), (9273, 2), (9277, 1), (9278, 1), (9281, 2), (9285, 1), (9286, 1), (9287, 1), (9289, 2), (9290, 2), (9293, 1), (9294, 1), (9298, 2), (9301, 1), (9302, 1), (9303, 1), (9305, 2), (9309, 1), (9311, 1), (9314, 2), (9318, 1), (9319, 1), (9326, 1), (9327, 1), (9330, 2), (9334, 1), (9335, 1), (9337, 2), (9338, 2), (9339, 2), (9341, 1), (9343, 1), (9345, 2), (9346, 2), (9347, 2), (9349, 1), (9353, 2), (9354, 2), (9355, 2), (9357, 1), (9358, 1), (9362, 2), (9363, 2), (9365, 1), (9366, 1), (9367, 1), (9373, 1), (9374, 1), (9377, 2), (9379, 2), (9381, 1), (9382, 1), (9383, 1), (9385, 2), (9389, 1), (9390, 1), (9391, 1), (9393, 2), (9395, 2), (9397, 1), (9398, 1), (9399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero47F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos47F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck47F

#print axioms MonskyCheck47F.sel_zero47F
#print axioms MonskyCheck47F.sel_pos47F
