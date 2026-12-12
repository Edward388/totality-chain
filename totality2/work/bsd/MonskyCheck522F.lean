/-
  bsd/MonskyCheck522F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 104201 ≤ n ≤ 104400, the lists of
  bsd/MonskyCheck522, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero522F   s₂(n) = 0 for every n in zeroList
    sel_pos522F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck522F
open MonskyCheck MonskyFast

def zeroList : List Nat := [104203, 104210, 104217, 104219, 104226, 104227, 104241, 104243, 104258, 104267, 104289, 104290, 104291, 104298, 104299, 104305, 104307, 104313, 104314, 104315, 104322, 104323, 104330, 104331, 104338, 104339, 104347, 104361, 104362, 104363, 104371, 104377, 104378, 104394]
def posList : List (Nat × Nat) := [(104201, 2), (104205, 1), (104206, 1), (104207, 1), (104209, 2), (104214, 3), (104215, 1), (104218, 2), (104221, 3), (104230, 1), (104231, 1), (104233, 2), (104234, 2), (104235, 2), (104237, 1), (104239, 1), (104242, 2), (104245, 3), (104246, 1), (104249, 2), (104251, 4), (104253, 1), (104254, 1), (104255, 3), (104257, 4), (104259, 2), (104261, 3), (104262, 3), (104263, 3), (104266, 2), (104269, 1), (104270, 1), (104271, 1), (104277, 1), (104278, 1), (104279, 3), (104281, 2), (104282, 2), (104285, 1), (104286, 1), (104287, 1), (104293, 1), (104294, 1), (104295, 3), (104297, 2), (104303, 1), (104306, 2), (104309, 1), (104311, 1), (104317, 1), (104318, 1), (104326, 1), (104327, 1), (104333, 3), (104334, 1), (104335, 1), (104341, 1), (104342, 1), (104343, 1), (104345, 2), (104349, 1), (104351, 3), (104353, 4), (104354, 2), (104357, 1), (104358, 1), (104359, 1), (104365, 1), (104366, 1), (104367, 1), (104369, 2), (104374, 1), (104379, 2), (104381, 1), (104383, 1), (104385, 2), (104386, 2), (104387, 2), (104389, 1), (104390, 1), (104393, 2), (104395, 2), (104397, 3), (104398, 3), (104399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero522F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos522F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck522F

#print axioms MonskyCheck522F.sel_zero522F
#print axioms MonskyCheck522F.sel_pos522F
