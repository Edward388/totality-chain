/-
  bsd/MonskyCheck363F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 72401 ≤ n ≤ 72600, the lists of
  bsd/MonskyCheck363, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero363F   s₂(n) = 0 for every n in zeroList
    sel_pos363F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck363F
open MonskyCheck MonskyFast

def zeroList : List Nat := [72409, 72411, 72419, 72435, 72442, 72443, 72457, 72458, 72466, 72467, 72474, 72483, 72489, 72490, 72498, 72506, 72514, 72515, 72523, 72530, 72537, 72538, 72547, 72554, 72563, 72578, 72586]
def posList : List (Nat × Nat) := [(72401, 2), (72402, 2), (72403, 2), (72406, 1), (72407, 1), (72410, 2), (72413, 1), (72415, 1), (72417, 2), (72418, 2), (72421, 1), (72426, 2), (72427, 2), (72429, 1), (72430, 1), (72431, 1), (72433, 2), (72434, 2), (72437, 1), (72438, 3), (72439, 1), (72445, 3), (72446, 1), (72447, 1), (72449, 2), (72451, 2), (72453, 1), (72454, 1), (72455, 1), (72461, 1), (72462, 1), (72463, 1), (72465, 2), (72469, 1), (72470, 1), (72478, 3), (72481, 2), (72482, 2), (72485, 1), (72487, 1), (72491, 2), (72493, 1), (72494, 1), (72497, 2), (72499, 2), (72502, 1), (72503, 1), (72505, 2), (72507, 2), (72509, 1), (72510, 1), (72511, 1), (72517, 1), (72518, 1), (72519, 1), (72521, 2), (72526, 1), (72527, 1), (72529, 2), (72533, 1), (72534, 1), (72535, 1), (72541, 1), (72542, 1), (72543, 1), (72545, 2), (72546, 2), (72551, 1), (72553, 2), (72555, 2), (72559, 1), (72562, 2), (72565, 1), (72566, 1), (72570, 2), (72571, 2), (72573, 1), (72574, 1), (72577, 2), (72579, 2), (72581, 3), (72582, 3), (72583, 3), (72587, 2), (72589, 1), (72590, 1), (72591, 1), (72593, 2), (72595, 2), (72597, 1), (72598, 1), (72599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero363F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos363F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck363F

#print axioms MonskyCheck363F.sel_zero363F
#print axioms MonskyCheck363F.sel_pos363F
