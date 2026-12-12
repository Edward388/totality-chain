/-
  bsd/MonskyCheck197F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 39201 ≤ n ≤ 39400, the lists of
  bsd/MonskyCheck197, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero197F   s₂(n) = 0 for every n in zeroList
    sel_pos197F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck197F
open MonskyCheck MonskyFast

def zeroList : List Nat := [39201, 39203, 39210, 39226, 39227, 39235, 39242, 39251, 39259, 39266, 39273, 39281, 39282, 39283, 39291, 39297, 39299, 39305, 39307, 39314, 39315, 39322, 39323, 39329, 39337, 39345, 39354, 39355, 39363, 39369, 39370, 39371, 39378, 39386, 39387]
def posList : List (Nat × Nat) := [(39202, 2), (39205, 3), (39206, 1), (39207, 1), (39209, 2), (39211, 2), (39214, 3), (39215, 1), (39217, 2), (39218, 2), (39219, 2), (39221, 1), (39223, 1), (39229, 1), (39230, 1), (39233, 2), (39234, 2), (39237, 1), (39238, 1), (39239, 1), (39241, 2), (39243, 2), (39245, 1), (39246, 1), (39247, 1), (39253, 1), (39254, 3), (39255, 1), (39257, 2), (39261, 1), (39262, 1), (39263, 3), (39265, 2), (39269, 1), (39270, 1), (39271, 1), (39274, 2), (39277, 1), (39278, 1), (39279, 1), (39286, 1), (39287, 3), (39289, 2), (39290, 2), (39293, 1), (39295, 1), (39301, 1), (39302, 1), (39306, 2), (39309, 1), (39310, 1), (39311, 1), (39313, 2), (39317, 1), (39318, 3), (39319, 1), (39327, 1), (39331, 2), (39333, 3), (39334, 1), (39335, 1), (39338, 2), (39341, 1), (39342, 1), (39343, 1), (39346, 2), (39351, 1), (39353, 2), (39358, 1), (39359, 1), (39361, 2), (39362, 2), (39365, 1), (39367, 1), (39373, 1), (39374, 1), (39379, 2), (39381, 1), (39382, 1), (39383, 1), (39385, 2), (39389, 1), (39390, 1), (39391, 1), (39394, 2), (39395, 2), (39397, 1), (39398, 1), (39399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero197F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos197F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck197F

#print axioms MonskyCheck197F.sel_zero197F
#print axioms MonskyCheck197F.sel_pos197F
