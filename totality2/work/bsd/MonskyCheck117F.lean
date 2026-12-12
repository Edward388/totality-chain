/-
  bsd/MonskyCheck117F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 23201 ≤ n ≤ 23400, the lists of
  bsd/MonskyCheck117, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero117F   s₂(n) = 0 for every n in zeroList
    sel_pos117F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck117F
open MonskyCheck MonskyFast

def zeroList : List Nat := [23203, 23210, 23227, 23242, 23249, 23251, 23289, 23290, 23291, 23298, 23306, 23313, 23315, 23323, 23330, 23339, 23347, 23354, 23363, 23370, 23371, 23379, 23387, 23394]
def posList : List (Nat × Nat) := [(23201, 2), (23205, 1), (23206, 3), (23207, 1), (23209, 2), (23213, 1), (23214, 1), (23215, 1), (23217, 2), (23218, 2), (23219, 2), (23221, 1), (23222, 1), (23223, 1), (23230, 1), (23231, 1), (23233, 2), (23234, 2), (23235, 2), (23237, 1), (23239, 1), (23241, 2), (23243, 2), (23245, 3), (23246, 1), (23253, 1), (23254, 3), (23255, 1), (23257, 2), (23258, 2), (23259, 2), (23261, 1), (23262, 1), (23263, 1), (23266, 2), (23267, 2), (23269, 1), (23270, 1), (23271, 1), (23277, 1), (23278, 1), (23279, 1), (23281, 2), (23282, 2), (23285, 1), (23286, 1), (23287, 1), (23293, 1), (23294, 1), (23295, 1), (23297, 2), (23299, 2), (23302, 1), (23303, 3), (23305, 2), (23307, 2), (23309, 1), (23311, 1), (23314, 2), (23317, 1), (23318, 3), (23321, 2), (23326, 1), (23327, 1), (23329, 4), (23331, 2), (23333, 1), (23334, 3), (23335, 1), (23338, 2), (23341, 3), (23342, 1), (23343, 1), (23345, 2), (23349, 1), (23351, 1), (23357, 1), (23358, 1), (23359, 3), (23361, 2), (23362, 2), (23365, 1), (23366, 1), (23367, 1), (23369, 2), (23374, 1), (23377, 4), (23378, 2), (23381, 1), (23383, 1), (23385, 2), (23386, 2), (23389, 1), (23390, 1), (23393, 2), (23395, 2), (23397, 1), (23398, 1), (23399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero117F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos117F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck117F

#print axioms MonskyCheck117F.sel_zero117F
#print axioms MonskyCheck117F.sel_pos117F
