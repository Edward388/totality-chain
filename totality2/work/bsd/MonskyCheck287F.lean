/-
  bsd/MonskyCheck287F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 57201 ≤ n ≤ 57400, the lists of
  bsd/MonskyCheck287, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero287F   s₂(n) = 0 for every n in zeroList
    sel_pos287F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck287F
open MonskyCheck MonskyFast

def zeroList : List Nat := [57202, 57203, 57209, 57210, 57218, 57219, 57234, 57235, 57242, 57251, 57259, 57273, 57274, 57282, 57283, 57289, 57290, 57297, 57299, 57307, 57315, 57322, 57323, 57331, 57338, 57345, 57346, 57347, 57353, 57361, 57362, 57363, 57369, 57370, 57371, 57378, 57385, 57395]
def posList : List (Nat × Nat) := [(57201, 2), (57205, 1), (57206, 1), (57207, 1), (57211, 2), (57214, 1), (57215, 1), (57217, 2), (57221, 1), (57223, 1), (57226, 2), (57227, 2), (57229, 1), (57230, 1), (57237, 1), (57238, 1), (57239, 1), (57241, 2), (57243, 2), (57246, 1), (57247, 1), (57253, 1), (57254, 1), (57255, 1), (57257, 2), (57261, 1), (57262, 1), (57263, 1), (57265, 4), (57266, 2), (57269, 1), (57270, 1), (57271, 1), (57277, 1), (57278, 1), (57279, 1), (57286, 1), (57287, 1), (57293, 1), (57295, 1), (57298, 2), (57301, 1), (57302, 1), (57305, 2), (57306, 2), (57309, 1), (57310, 3), (57311, 3), (57313, 2), (57314, 2), (57317, 1), (57318, 1), (57326, 1), (57327, 3), (57329, 2), (57333, 1), (57334, 1), (57335, 1), (57337, 2), (57341, 1), (57342, 1), (57343, 1), (57349, 1), (57351, 1), (57355, 2), (57358, 1), (57359, 3), (57365, 1), (57367, 1), (57373, 1), (57374, 1), (57377, 2), (57381, 1), (57382, 1), (57383, 1), (57386, 2), (57387, 2), (57389, 1), (57390, 1), (57391, 1), (57394, 2), (57397, 1), (57398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero287F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos287F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck287F

#print axioms MonskyCheck287F.sel_zero287F
#print axioms MonskyCheck287F.sel_pos287F
