/-
  bsd/MonskyCheck277F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 55201 ≤ n ≤ 55400, the lists of
  bsd/MonskyCheck277, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero277F   s₂(n) = 0 for every n in zeroList
    sel_pos277F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck277F
open MonskyCheck MonskyFast

def zeroList : List Nat := [55203, 55209, 55211, 55218, 55219, 55227, 55235, 55243, 55257, 55258, 55259, 55265, 55281, 55282, 55283, 55291, 55298, 55306, 55307, 55329, 55330, 55331, 55338, 55339, 55347, 55353, 55362, 55363, 55379, 55385]
def posList : List (Nat × Nat) := [(55201, 2), (55202, 2), (55205, 3), (55207, 1), (55210, 2), (55213, 1), (55214, 1), (55217, 2), (55221, 1), (55222, 1), (55226, 2), (55229, 1), (55230, 1), (55231, 1), (55234, 2), (55237, 1), (55238, 1), (55239, 1), (55241, 2), (55245, 1), (55246, 1), (55247, 1), (55249, 2), (55253, 1), (55254, 1), (55255, 1), (55261, 3), (55262, 1), (55266, 2), (55267, 2), (55270, 1), (55271, 1), (55273, 2), (55274, 2), (55277, 1), (55279, 3), (55285, 1), (55286, 3), (55289, 2), (55290, 2), (55293, 1), (55294, 1), (55295, 1), (55299, 2), (55301, 1), (55302, 1), (55303, 1), (55309, 1), (55310, 1), (55311, 1), (55313, 2), (55315, 2), (55317, 1), (55318, 1), (55319, 1), (55322, 2), (55326, 1), (55327, 1), (55333, 1), (55334, 1), (55335, 1), (55337, 2), (55342, 1), (55343, 1), (55345, 2), (55346, 2), (55349, 1), (55351, 1), (55354, 2), (55355, 2), (55357, 1), (55358, 3), (55361, 2), (55365, 1), (55366, 1), (55367, 1), (55369, 2), (55371, 2), (55373, 1), (55374, 1), (55378, 2), (55381, 1), (55382, 1), (55383, 1), (55387, 2), (55389, 1), (55390, 1), (55391, 1), (55393, 2), (55394, 2), (55397, 1), (55398, 1), (55399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero277F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos277F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck277F

#print axioms MonskyCheck277F.sel_zero277F
#print axioms MonskyCheck277F.sel_pos277F
