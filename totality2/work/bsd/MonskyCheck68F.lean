/-
  bsd/MonskyCheck68F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 13401 ≤ n ≤ 13600, the lists of
  bsd/MonskyCheck68, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero68F   s₂(n) = 0 for every n in zeroList
    sel_pos68F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck68F
open MonskyCheck MonskyFast

def zeroList : List Nat := [13402, 13409, 13411, 13418, 13433, 13434, 13435, 13443, 13449, 13451, 13458, 13459, 13466, 13483, 13497, 13498, 13499, 13506, 13521, 13523, 13529, 13530, 13547, 13562, 13569, 13570, 13571, 13578, 13594]
def posList : List (Nat × Nat) := [(13403, 2), (13405, 1), (13406, 1), (13407, 1), (13413, 1), (13414, 3), (13415, 1), (13417, 2), (13421, 1), (13422, 1), (13423, 1), (13427, 2), (13429, 1), (13430, 1), (13438, 1), (13439, 1), (13441, 2), (13442, 2), (13445, 3), (13447, 1), (13453, 1), (13457, 2), (13461, 1), (13462, 1), (13463, 1), (13465, 2), (13469, 1), (13470, 1), (13471, 1), (13474, 2), (13477, 1), (13478, 1), (13479, 1), (13481, 2), (13485, 1), (13486, 1), (13487, 1), (13489, 2), (13490, 2), (13493, 1), (13494, 1), (13495, 1), (13501, 1), (13502, 1), (13503, 1), (13505, 2), (13507, 2), (13510, 1), (13511, 1), (13513, 2), (13514, 2), (13515, 2), (13517, 1), (13519, 1), (13522, 2), (13526, 1), (13531, 2), (13533, 1), (13534, 1), (13535, 1), (13537, 2), (13538, 2), (13539, 2), (13541, 1), (13542, 1), (13543, 1), (13546, 2), (13549, 3), (13551, 1), (13553, 2), (13555, 2), (13557, 1), (13558, 1), (13559, 1), (13561, 2), (13565, 1), (13566, 1), (13567, 1), (13574, 3), (13577, 2), (13579, 2), (13582, 1), (13585, 2), (13586, 2), (13587, 2), (13589, 1), (13591, 1), (13593, 2), (13595, 2), (13597, 1), (13598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero68F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos68F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck68F

#print axioms MonskyCheck68F.sel_zero68F
#print axioms MonskyCheck68F.sel_pos68F
