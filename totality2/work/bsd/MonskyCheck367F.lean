/-
  bsd/MonskyCheck367F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 73201 ≤ n ≤ 73400, the lists of
  bsd/MonskyCheck367, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero367F   s₂(n) = 0 for every n in zeroList
    sel_pos367F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck367F
open MonskyCheck MonskyFast

def zeroList : List Nat := [73203, 73217, 73218, 73219, 73226, 73227, 73243, 73249, 73257, 73258, 73259, 73266, 73267, 73274, 73281, 73282, 73289, 73290, 73291, 73298, 73299, 73306, 73321, 73329, 73330, 73331, 73337, 73338, 73339, 73347, 73354, 73355, 73362, 73363, 73378, 73379, 73387]
def posList : List (Nat × Nat) := [(73201, 2), (73202, 2), (73207, 1), (73209, 2), (73210, 2), (73211, 2), (73213, 1), (73214, 1), (73221, 1), (73222, 1), (73223, 1), (73229, 1), (73230, 1), (73231, 1), (73234, 2), (73235, 2), (73237, 1), (73238, 1), (73239, 1), (73241, 2), (73245, 1), (73246, 1), (73247, 3), (73253, 1), (73254, 1), (73261, 3), (73262, 3), (73263, 1), (73265, 2), (73270, 1), (73271, 1), (73273, 2), (73277, 1), (73279, 3), (73285, 1), (73286, 1), (73293, 1), (73294, 1), (73295, 1), (73297, 2), (73301, 1), (73302, 1), (73303, 1), (73307, 2), (73309, 1), (73310, 1), (73311, 1), (73313, 2), (73315, 2), (73317, 1), (73318, 1), (73319, 1), (73322, 2), (73327, 1), (73333, 3), (73334, 1), (73335, 1), (73342, 1), (73343, 1), (73345, 2), (73349, 1), (73351, 1), (73357, 1), (73358, 1), (73361, 2), (73365, 1), (73366, 1), (73367, 3), (73369, 2), (73370, 2), (73371, 2), (73373, 1), (73374, 1), (73381, 1), (73382, 1), (73383, 1), (73385, 2), (73389, 1), (73390, 1), (73391, 1), (73393, 2), (73394, 2), (73397, 1), (73398, 1), (73399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero367F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos367F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck367F

#print axioms MonskyCheck367F.sel_zero367F
#print axioms MonskyCheck367F.sel_pos367F
