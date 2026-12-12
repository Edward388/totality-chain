/-
  bsd/MonskyCheck407F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 81201 ≤ n ≤ 81400, the lists of
  bsd/MonskyCheck407, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero407F   s₂(n) = 0 for every n in zeroList
    sel_pos407F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck407F
open MonskyCheck MonskyFast

def zeroList : List Nat := [81201, 81202, 81203, 81210, 81211, 81235, 81249, 81251, 81257, 81258, 81259, 81266, 81273, 81274, 81283, 81290, 81299, 81305, 81307, 81313, 81314, 81321, 81331, 81337, 81338, 81339, 81354, 81355, 81370, 81371, 81377, 81379, 81386, 81393, 81395]
def posList : List (Nat × Nat) := [(81205, 3), (81206, 3), (81213, 1), (81214, 1), (81215, 1), (81217, 4), (81218, 2), (81219, 2), (81221, 1), (81222, 3), (81223, 1), (81226, 2), (81227, 2), (81229, 1), (81230, 1), (81231, 1), (81233, 2), (81237, 1), (81238, 1), (81239, 1), (81241, 2), (81245, 3), (81246, 1), (81247, 3), (81253, 1), (81254, 1), (81255, 1), (81262, 1), (81263, 1), (81265, 2), (81267, 2), (81269, 3), (81271, 1), (81277, 1), (81278, 1), (81281, 2), (81282, 2), (81285, 1), (81286, 3), (81287, 1), (81293, 1), (81294, 1), (81295, 3), (81298, 2), (81301, 1), (81302, 1), (81303, 1), (81309, 1), (81310, 1), (81311, 1), (81317, 3), (81318, 1), (81319, 3), (81322, 2), (81323, 2), (81326, 1), (81327, 1), (81329, 2), (81330, 2), (81334, 3), (81335, 1), (81341, 3), (81343, 1), (81345, 2), (81346, 2), (81347, 2), (81349, 1), (81353, 2), (81357, 1), (81358, 1), (81359, 1), (81361, 2), (81362, 4), (81363, 2), (81365, 1), (81366, 3), (81367, 1), (81373, 1), (81374, 1), (81381, 1), (81382, 1), (81383, 1), (81385, 2), (81390, 1), (81391, 1), (81394, 2), (81397, 1), (81398, 1), (81399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero407F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos407F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck407F

#print axioms MonskyCheck407F.sel_zero407F
#print axioms MonskyCheck407F.sel_pos407F
