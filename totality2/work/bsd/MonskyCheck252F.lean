/-
  bsd/MonskyCheck252F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 50201 ≤ n ≤ 50400, the lists of
  bsd/MonskyCheck252, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero252F   s₂(n) = 0 for every n in zeroList
    sel_pos252F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck252F
open MonskyCheck MonskyFast

def zeroList : List Nat := [50203, 50209, 50210, 50217, 50218, 50219, 50227, 50234, 50241, 50243, 50258, 50259, 50267, 50289, 50291, 50298, 50299, 50322, 50331, 50339, 50353, 50361, 50363, 50370, 50371, 50378, 50387, 50394]
def posList : List (Nat × Nat) := [(50201, 2), (50205, 1), (50206, 1), (50207, 1), (50213, 3), (50214, 1), (50221, 1), (50222, 1), (50223, 1), (50226, 2), (50230, 1), (50231, 1), (50233, 2), (50235, 2), (50237, 1), (50239, 3), (50242, 2), (50245, 1), (50246, 1), (50249, 2), (50251, 2), (50253, 1), (50254, 1), (50257, 2), (50261, 1), (50262, 3), (50263, 1), (50266, 2), (50269, 3), (50270, 1), (50271, 1), (50273, 2), (50277, 1), (50278, 1), (50279, 3), (50281, 2), (50282, 2), (50285, 1), (50287, 1), (50290, 2), (50293, 1), (50294, 1), (50295, 1), (50297, 2), (50302, 3), (50303, 1), (50305, 2), (50306, 2), (50307, 2), (50309, 1), (50311, 1), (50313, 2), (50314, 2), (50315, 2), (50317, 1), (50318, 1), (50321, 2), (50326, 1), (50327, 1), (50329, 2), (50330, 2), (50333, 1), (50334, 1), (50335, 1), (50338, 2), (50341, 1), (50342, 1), (50343, 1), (50345, 2), (50347, 2), (50349, 1), (50351, 3), (50354, 4), (50357, 1), (50358, 1), (50359, 1), (50365, 1), (50366, 1), (50367, 1), (50369, 2), (50374, 3), (50377, 2), (50379, 2), (50381, 1), (50383, 1), (50385, 2), (50386, 2), (50389, 3), (50390, 1), (50393, 2), (50395, 2), (50397, 1), (50398, 1), (50399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero252F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos252F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck252F

#print axioms MonskyCheck252F.sel_zero252F
#print axioms MonskyCheck252F.sel_pos252F
