/-
  bsd/MonskyCheck52F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 10201 ≤ n ≤ 10400, the lists of
  bsd/MonskyCheck52, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero52F   s₂(n) = 0 for every n in zeroList
    sel_pos52F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck52F
open MonskyCheck MonskyFast

def zeroList : List Nat := [10202, 10203, 10209, 10210, 10211, 10218, 10235, 10243, 10259, 10267, 10274, 10281, 10298, 10307, 10315, 10322, 10330, 10331, 10338, 10347, 10353, 10362, 10363, 10378, 10379, 10393, 10394]
def posList : List (Nat × Nat) := [(10205, 1), (10207, 1), (10213, 1), (10214, 1), (10217, 2), (10219, 2), (10221, 1), (10222, 1), (10223, 1), (10226, 2), (10227, 2), (10229, 1), (10230, 1), (10231, 1), (10234, 2), (10237, 3), (10238, 1), (10239, 1), (10245, 1), (10246, 1), (10247, 1), (10249, 2), (10253, 1), (10254, 1), (10255, 1), (10257, 2), (10258, 2), (10261, 1), (10262, 1), (10263, 1), (10265, 2), (10266, 2), (10270, 1), (10271, 1), (10273, 2), (10277, 1), (10279, 1), (10282, 2), (10283, 2), (10286, 1), (10289, 2), (10291, 2), (10293, 1), (10294, 1), (10295, 3), (10297, 2), (10299, 2), (10301, 1), (10302, 1), (10303, 1), (10306, 2), (10310, 1), (10311, 1), (10313, 2), (10317, 1), (10318, 1), (10319, 1), (10321, 2), (10326, 1), (10327, 3), (10329, 2), (10333, 1), (10334, 1), (10335, 1), (10337, 2), (10342, 1), (10343, 1), (10345, 2), (10346, 2), (10349, 1), (10351, 1), (10354, 2), (10355, 2), (10357, 1), (10358, 1), (10361, 2), (10365, 1), (10366, 3), (10367, 3), (10369, 2), (10370, 2), (10371, 2), (10373, 1), (10374, 1), (10381, 1), (10382, 1), (10383, 1), (10385, 2), (10387, 2), (10389, 1), (10390, 1), (10391, 1), (10397, 1), (10398, 1), (10399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero52F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos52F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck52F

#print axioms MonskyCheck52F.sel_zero52F
#print axioms MonskyCheck52F.sel_pos52F
