/-
  bsd/MonskyCheck152F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 30201 ≤ n ≤ 30400, the lists of
  bsd/MonskyCheck152, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero152F   s₂(n) = 0 for every n in zeroList
    sel_pos152F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck152F
open MonskyCheck MonskyFast

def zeroList : List Nat := [30201, 30202, 30203, 30210, 30211, 30219, 30235, 30243, 30259, 30266, 30273, 30281, 30290, 30297, 30298, 30306, 30307, 30314, 30323, 30346, 30347, 30354, 30355, 30369, 30370, 30378, 30385]
def posList : List (Nat × Nat) := [(30205, 1), (30206, 1), (30207, 1), (30209, 4), (30214, 1), (30215, 1), (30217, 2), (30218, 2), (30221, 1), (30223, 1), (30226, 2), (30227, 2), (30229, 1), (30230, 1), (30234, 2), (30237, 1), (30238, 1), (30239, 1), (30241, 2), (30242, 2), (30245, 1), (30247, 3), (30253, 1), (30254, 1), (30255, 1), (30257, 2), (30261, 1), (30262, 1), (30263, 1), (30265, 2), (30269, 1), (30270, 3), (30271, 1), (30274, 2), (30277, 3), (30278, 1), (30279, 1), (30283, 2), (30286, 1), (30287, 3), (30289, 2), (30291, 2), (30293, 1), (30295, 1), (30299, 2), (30301, 3), (30302, 1), (30305, 2), (30309, 1), (30310, 1), (30311, 3), (30313, 2), (30315, 2), (30317, 1), (30318, 1), (30319, 1), (30322, 2), (30326, 3), (30327, 1), (30329, 2), (30333, 1), (30334, 1), (30335, 1), (30337, 2), (30338, 2), (30341, 1), (30342, 1), (30343, 1), (30349, 1), (30351, 1), (30353, 2), (30358, 3), (30359, 3), (30361, 4), (30362, 2), (30363, 2), (30365, 1), (30367, 1), (30373, 1), (30374, 1), (30377, 2), (30379, 2), (30381, 1), (30382, 1), (30383, 1), (30386, 2), (30387, 2), (30389, 1), (30390, 1), (30391, 1), (30394, 2), (30395, 2), (30397, 1), (30398, 1), (30399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero152F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos152F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck152F

#print axioms MonskyCheck152F.sel_zero152F
#print axioms MonskyCheck152F.sel_pos152F
