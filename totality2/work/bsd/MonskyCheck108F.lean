/-
  bsd/MonskyCheck108F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 21401 ≤ n ≤ 21600, the lists of
  bsd/MonskyCheck108, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero108F   s₂(n) = 0 for every n in zeroList
    sel_pos108F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck108F
open MonskyCheck MonskyFast

def zeroList : List Nat := [21410, 21418, 21419, 21426, 21434, 21441, 21451, 21457, 21466, 21467, 21482, 21489, 21491, 21498, 21499, 21514, 21515, 21523, 21530, 21539, 21547, 21554, 21561, 21562, 21563, 21578, 21579, 21586, 21587, 21593, 21594, 21595]
def posList : List (Nat × Nat) := [(21401, 2), (21403, 2), (21405, 1), (21406, 1), (21407, 1), (21409, 2), (21414, 3), (21415, 1), (21421, 1), (21422, 1), (21423, 1), (21427, 2), (21430, 1), (21431, 1), (21433, 2), (21435, 2), (21437, 1), (21439, 1), (21442, 2), (21443, 2), (21445, 3), (21446, 1), (21449, 2), (21453, 1), (21454, 3), (21455, 1), (21458, 2), (21459, 2), (21461, 1), (21469, 1), (21470, 1), (21471, 1), (21473, 2), (21477, 1), (21478, 1), (21479, 3), (21481, 2), (21485, 1), (21486, 1), (21487, 1), (21490, 2), (21493, 1), (21494, 3), (21495, 1), (21497, 2), (21502, 1), (21503, 1), (21505, 2), (21506, 2), (21507, 2), (21509, 1), (21513, 2), (21517, 1), (21518, 1), (21521, 2), (21522, 2), (21526, 1), (21527, 1), (21529, 2), (21531, 2), (21533, 3), (21534, 1), (21535, 1), (21541, 1), (21542, 1), (21543, 1), (21545, 2), (21549, 1), (21551, 1), (21553, 2), (21557, 1), (21558, 1), (21559, 1), (21565, 1), (21566, 1), (21567, 1), (21569, 2), (21570, 2), (21571, 2), (21574, 1), (21577, 2), (21581, 1), (21583, 1), (21585, 2), (21589, 1), (21590, 1), (21597, 1), (21598, 1), (21599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero108F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos108F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck108F

#print axioms MonskyCheck108F.sel_zero108F
#print axioms MonskyCheck108F.sel_pos108F
