/-
  bsd/MonskyCheck127F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 25201 ≤ n ≤ 25400, the lists of
  bsd/MonskyCheck127, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero127F   s₂(n) = 0 for every n in zeroList
    sel_pos127F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck127F
open MonskyCheck MonskyFast

def zeroList : List Nat := [25201, 25219, 25226, 25241, 25242, 25243, 25257, 25266, 25274, 25305, 25306, 25307, 25314, 25323, 25329, 25330, 25338, 25339, 25346, 25347, 25354, 25370, 25377, 25386, 25387, 25393, 25395]
def posList : List (Nat × Nat) := [(25202, 2), (25203, 2), (25206, 3), (25207, 1), (25210, 2), (25211, 2), (25213, 1), (25214, 3), (25217, 2), (25221, 3), (25222, 1), (25223, 1), (25229, 1), (25231, 3), (25233, 2), (25234, 2), (25237, 1), (25238, 1), (25239, 1), (25246, 1), (25247, 1), (25249, 2), (25251, 2), (25253, 1), (25255, 1), (25258, 2), (25259, 2), (25261, 1), (25262, 1), (25265, 2), (25267, 2), (25269, 1), (25271, 1), (25273, 2), (25277, 1), (25278, 1), (25279, 3), (25282, 2), (25283, 2), (25285, 3), (25286, 1), (25287, 1), (25291, 2), (25293, 1), (25294, 1), (25295, 1), (25297, 4), (25298, 2), (25301, 1), (25302, 1), (25303, 1), (25309, 1), (25310, 1), (25311, 1), (25313, 2), (25315, 2), (25318, 1), (25319, 1), (25321, 2), (25322, 2), (25327, 1), (25331, 2), (25334, 1), (25337, 2), (25341, 1), (25342, 1), (25343, 1), (25345, 2), (25349, 1), (25351, 1), (25355, 2), (25357, 1), (25358, 1), (25359, 1), (25361, 2), (25363, 2), (25365, 1), (25366, 3), (25367, 1), (25369, 2), (25373, 1), (25374, 1), (25378, 2), (25379, 2), (25381, 1), (25383, 1), (25385, 2), (25390, 1), (25391, 1), (25394, 2), (25397, 3), (25399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero127F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos127F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck127F

#print axioms MonskyCheck127F.sel_zero127F
#print axioms MonskyCheck127F.sel_pos127F
