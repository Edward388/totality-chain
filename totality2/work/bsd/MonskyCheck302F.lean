/-
  bsd/MonskyCheck302F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 60201 ≤ n ≤ 60400, the lists of
  bsd/MonskyCheck302, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero302F   s₂(n) = 0 for every n in zeroList
    sel_pos302F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck302F
open MonskyCheck MonskyFast

def zeroList : List Nat := [60203, 60211, 60218, 60227, 60233, 60234, 60235, 60241, 60242, 60243, 60249, 60251, 60259, 60266, 60283, 60290, 60297, 60298, 60299, 60305, 60307, 60313, 60314, 60321, 60329, 60330, 60331, 60362, 60369, 60370, 60386, 60387, 60393, 60394, 60395]
def posList : List (Nat × Nat) := [(60202, 2), (60205, 3), (60206, 1), (60207, 1), (60209, 2), (60213, 1), (60214, 1), (60215, 1), (60217, 2), (60222, 1), (60223, 1), (60226, 2), (60229, 3), (60230, 1), (60231, 1), (60238, 1), (60239, 1), (60245, 3), (60247, 1), (60253, 1), (60254, 1), (60257, 2), (60261, 1), (60262, 1), (60263, 1), (60265, 2), (60267, 2), (60269, 1), (60271, 1), (60274, 2), (60277, 1), (60278, 1), (60279, 1), (60281, 2), (60285, 1), (60286, 1), (60289, 2), (60293, 1), (60294, 1), (60295, 1), (60301, 1), (60302, 1), (60303, 1), (60310, 1), (60311, 3), (60315, 2), (60317, 1), (60322, 2), (60323, 2), (60326, 1), (60334, 1), (60335, 1), (60337, 2), (60338, 2), (60339, 2), (60341, 1), (60342, 1), (60343, 1), (60346, 2), (60347, 4), (60349, 3), (60351, 1), (60353, 2), (60355, 2), (60357, 1), (60358, 1), (60359, 1), (60361, 2), (60365, 1), (60366, 1), (60367, 3), (60371, 2), (60373, 1), (60374, 1), (60377, 2), (60378, 2), (60382, 1), (60383, 1), (60385, 2), (60389, 1), (60391, 1), (60397, 1), (60398, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero302F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos302F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck302F

#print axioms MonskyCheck302F.sel_zero302F
#print axioms MonskyCheck302F.sel_pos302F
