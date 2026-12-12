/-
  bsd/MonskyCheck483F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 96401 ≤ n ≤ 96600, the lists of
  bsd/MonskyCheck483, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero483F   s₂(n) = 0 for every n in zeroList
    sel_pos483F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck483F
open MonskyCheck MonskyFast

def zeroList : List Nat := [96402, 96403, 96419, 96427, 96434, 96442, 96443, 96449, 96451, 96466, 96467, 96474, 96482, 96483, 96514, 96515, 96522, 96523, 96529, 96531, 96537, 96538, 96539, 96546, 96569, 96571, 96578, 96587]
def posList : List (Nat × Nat) := [(96401, 2), (96405, 1), (96406, 3), (96407, 1), (96409, 2), (96410, 2), (96411, 2), (96413, 1), (96414, 1), (96415, 1), (96418, 2), (96421, 1), (96422, 1), (96423, 1), (96429, 1), (96430, 1), (96431, 1), (96433, 2), (96438, 1), (96439, 3), (96441, 2), (96445, 3), (96447, 3), (96454, 1), (96455, 1), (96457, 2), (96458, 2), (96459, 2), (96461, 1), (96463, 1), (96465, 2), (96469, 1), (96470, 1), (96473, 2), (96477, 1), (96478, 1), (96479, 1), (96485, 1), (96486, 1), (96487, 1), (96490, 2), (96491, 2), (96493, 1), (96494, 1), (96495, 1), (96497, 2), (96501, 1), (96502, 3), (96503, 1), (96505, 2), (96506, 2), (96509, 1), (96510, 1), (96511, 1), (96513, 2), (96517, 1), (96518, 1), (96519, 1), (96521, 2), (96527, 1), (96533, 1), (96535, 1), (96541, 3), (96542, 1), (96545, 2), (96547, 2), (96549, 1), (96551, 1), (96553, 2), (96554, 2), (96555, 2), (96557, 1), (96559, 3), (96562, 2), (96563, 2), (96565, 1), (96566, 1), (96567, 1), (96573, 1), (96574, 1), (96577, 2), (96581, 1), (96582, 1), (96583, 1), (96585, 2), (96586, 2), (96589, 1), (96590, 1), (96591, 1), (96593, 2), (96594, 2), (96595, 2), (96598, 1), (96599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero483F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos483F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck483F

#print axioms MonskyCheck483F.sel_zero483F
#print axioms MonskyCheck483F.sel_pos483F
