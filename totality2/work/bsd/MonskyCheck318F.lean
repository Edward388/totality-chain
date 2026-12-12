/-
  bsd/MonskyCheck318F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 63401 ≤ n ≤ 63600, the lists of
  bsd/MonskyCheck318, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero318F   s₂(n) = 0 for every n in zeroList
    sel_pos318F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck318F
open MonskyCheck MonskyFast

def zeroList : List Nat := [63402, 63403, 63410, 63411, 63417, 63418, 63419, 63435, 63443, 63449, 63451, 63467, 63474, 63482, 63489, 63490, 63498, 63499, 63514, 63515, 63523, 63530, 63537, 63547, 63554, 63555, 63561, 63562, 63569, 63571, 63578, 63587, 63593, 63595]
def posList : List (Nat × Nat) := [(63401, 2), (63407, 1), (63409, 2), (63413, 1), (63415, 1), (63421, 1), (63422, 1), (63427, 2), (63429, 1), (63430, 1), (63431, 1), (63433, 2), (63434, 2), (63437, 1), (63438, 3), (63439, 1), (63442, 2), (63445, 3), (63446, 1), (63447, 1), (63453, 1), (63454, 1), (63457, 2), (63458, 2), (63461, 1), (63462, 1), (63463, 1), (63465, 2), (63466, 2), (63469, 1), (63470, 1), (63471, 1), (63473, 2), (63478, 1), (63479, 1), (63481, 2), (63483, 2), (63485, 1), (63487, 1), (63491, 2), (63493, 1), (63494, 1), (63497, 2), (63501, 1), (63502, 1), (63503, 1), (63505, 2), (63506, 2), (63507, 2), (63509, 3), (63510, 3), (63511, 1), (63517, 1), (63518, 1), (63519, 1), (63521, 2), (63526, 1), (63527, 1), (63529, 2), (63533, 1), (63534, 1), (63535, 1), (63538, 2), (63539, 2), (63541, 1), (63542, 1), (63543, 1), (63545, 2), (63546, 2), (63551, 1), (63557, 3), (63559, 1), (63563, 2), (63565, 1), (63566, 1), (63570, 2), (63573, 1), (63574, 1), (63577, 2), (63579, 2), (63581, 1), (63582, 1), (63583, 1), (63586, 2), (63589, 1), (63590, 1), (63591, 1), (63597, 1), (63598, 1), (63599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero318F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos318F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck318F

#print axioms MonskyCheck318F.sel_zero318F
#print axioms MonskyCheck318F.sel_pos318F
