/-
  bsd/MonskyCheck498F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 99401 ≤ n ≤ 99600, the lists of
  bsd/MonskyCheck498, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero498F   s₂(n) = 0 for every n in zeroList
    sel_pos498F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck498F
open MonskyCheck MonskyFast

def zeroList : List Nat := [99402, 99403, 99410, 99417, 99418, 99419, 99427, 99443, 99451, 99466, 99467, 99473, 99474, 99482, 99483, 99490, 99491, 99499, 99505, 99506, 99507, 99514, 99523, 99530, 99537, 99538, 99539, 99545, 99554, 99555, 99561, 99562, 99563, 99570, 99571, 99578, 99579, 99586, 99593]
def posList : List (Nat × Nat) := [(99401, 2), (99406, 1), (99407, 1), (99409, 2), (99411, 2), (99413, 3), (99415, 1), (99422, 1), (99426, 2), (99429, 1), (99430, 1), (99431, 1), (99433, 4), (99434, 2), (99435, 2), (99437, 1), (99438, 1), (99439, 1), (99442, 2), (99445, 3), (99446, 1), (99447, 1), (99449, 2), (99453, 1), (99454, 1), (99455, 1), (99457, 2), (99461, 1), (99463, 1), (99465, 2), (99469, 1), (99471, 1), (99478, 1), (99479, 3), (99481, 2), (99485, 3), (99487, 1), (99489, 2), (99493, 3), (99494, 1), (99497, 2), (99498, 2), (99501, 1), (99502, 1), (99503, 1), (99509, 1), (99510, 1), (99511, 1), (99515, 2), (99517, 1), (99518, 1), (99521, 2), (99526, 1), (99527, 1), (99529, 2), (99533, 1), (99534, 1), (99535, 1), (99542, 1), (99543, 1), (99546, 2), (99547, 2), (99551, 1), (99553, 2), (99557, 1), (99559, 1), (99565, 1), (99566, 1), (99569, 4), (99573, 1), (99574, 1), (99577, 2), (99581, 1), (99582, 1), (99587, 2), (99589, 1), (99590, 1), (99591, 1), (99595, 2), (99597, 1), (99598, 1), (99599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero498F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos498F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck498F

#print axioms MonskyCheck498F.sel_zero498F
#print axioms MonskyCheck498F.sel_pos498F
