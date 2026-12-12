/-
  bsd/MonskyCheck412F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 82201 ≤ n ≤ 82400, the lists of
  bsd/MonskyCheck412, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero412F   s₂(n) = 0 for every n in zeroList
    sel_pos412F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck412F
open MonskyCheck MonskyFast

def zeroList : List Nat := [82209, 82210, 82219, 82234, 82235, 82258, 82266, 82267, 82281, 82282, 82283, 82289, 82298, 82307, 82313, 82315, 82329, 82330, 82331, 82338, 82339, 82345, 82347, 82355, 82362, 82370, 82378, 82387]
def posList : List (Nat × Nat) := [(82201, 2), (82202, 2), (82203, 2), (82205, 5), (82207, 1), (82211, 2), (82213, 1), (82214, 1), (82217, 2), (82218, 2), (82221, 1), (82223, 1), (82226, 2), (82227, 2), (82229, 1), (82230, 1), (82231, 1), (82237, 1), (82238, 1), (82239, 1), (82241, 2), (82243, 2), (82245, 1), (82246, 3), (82247, 1), (82249, 4), (82253, 1), (82254, 1), (82255, 1), (82257, 2), (82259, 2), (82261, 1), (82262, 1), (82263, 1), (82265, 2), (82270, 1), (82273, 2), (82274, 2), (82277, 1), (82279, 1), (82285, 1), (82286, 1), (82290, 2), (82291, 2), (82293, 1), (82294, 1), (82295, 1), (82297, 4), (82299, 2), (82301, 1), (82302, 3), (82306, 2), (82309, 3), (82310, 1), (82311, 1), (82317, 1), (82318, 1), (82319, 3), (82321, 2), (82322, 2), (82326, 1), (82327, 1), (82333, 1), (82334, 3), (82335, 1), (82337, 2), (82342, 1), (82343, 1), (82346, 2), (82349, 1), (82351, 1), (82353, 2), (82354, 2), (82357, 1), (82358, 1), (82361, 2), (82363, 2), (82366, 1), (82367, 1), (82371, 2), (82373, 1), (82374, 3), (82379, 2), (82381, 1), (82382, 3), (82383, 1), (82385, 2), (82389, 1), (82390, 1), (82391, 3), (82393, 2), (82394, 2), (82397, 1), (82398, 1), (82399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero412F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos412F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck412F

#print axioms MonskyCheck412F.sel_zero412F
#print axioms MonskyCheck412F.sel_pos412F
