/-
  bsd/MonskyCheck813F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 162401 ≤ n ≤ 162600, the lists of
  bsd/MonskyCheck813, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero813F   s₂(n) = 0 for every n in zeroList
    sel_pos813F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck813F
open MonskyCheck MonskyFast

def zeroList : List Nat := [162402, 162410, 162411, 162417, 162419, 162427, 162442, 162443, 162451, 162458, 162474, 162481, 162489, 162497, 162498, 162499, 162505, 162506, 162507, 162514, 162515, 162521, 162523, 162530, 162537, 162546, 162554, 162555, 162561, 162563, 162569, 162570, 162571, 162586]
def posList : List (Nat × Nat) := [(162401, 2), (162406, 1), (162407, 1), (162413, 1), (162415, 1), (162421, 1), (162422, 1), (162426, 2), (162429, 1), (162430, 1), (162431, 1), (162433, 2), (162434, 4), (162437, 1), (162438, 3), (162439, 1), (162445, 1), (162446, 1), (162447, 3), (162449, 2), (162453, 1), (162454, 3), (162455, 1), (162457, 2), (162461, 3), (162462, 1), (162463, 3), (162465, 2), (162466, 2), (162467, 2), (162469, 1), (162470, 1), (162471, 1), (162473, 2), (162478, 1), (162479, 1), (162482, 2), (162483, 2), (162485, 1), (162487, 1), (162490, 2), (162491, 2), (162493, 1), (162494, 3), (162501, 1), (162502, 1), (162509, 1), (162510, 1), (162511, 1), (162517, 1), (162518, 1), (162519, 1), (162526, 1), (162527, 1), (162529, 2), (162534, 1), (162535, 1), (162538, 2), (162539, 2), (162541, 1), (162542, 1), (162543, 1), (162545, 2), (162547, 2), (162551, 1), (162553, 2), (162557, 1), (162559, 1), (162562, 2), (162565, 3), (162566, 1), (162573, 3), (162574, 1), (162577, 2), (162579, 2), (162581, 1), (162583, 1), (162587, 2), (162589, 1), (162590, 1), (162591, 1), (162593, 2), (162595, 2), (162597, 1), (162598, 1), (162599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero813F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos813F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck813F

#print axioms MonskyCheck813F.sel_zero813F
#print axioms MonskyCheck813F.sel_pos813F
