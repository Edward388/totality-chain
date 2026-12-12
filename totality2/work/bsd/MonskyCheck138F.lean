/-
  bsd/MonskyCheck138F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 27401 ≤ n ≤ 27600, the lists of
  bsd/MonskyCheck138, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero138F   s₂(n) = 0 for every n in zeroList
    sel_pos138F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck138F
open MonskyCheck MonskyFast

def zeroList : List Nat := [27402, 27403, 27410, 27411, 27417, 27418, 27426, 27427, 27434, 27435, 27443, 27473, 27474, 27483, 27490, 27499, 27507, 27514, 27515, 27530, 27539, 27545, 27546, 27553, 27561, 27562, 27563, 27569, 27570, 27571, 27577, 27578, 27579, 27586]
def posList : List (Nat × Nat) := [(27401, 2), (27406, 1), (27407, 1), (27409, 2), (27413, 1), (27415, 1), (27419, 2), (27421, 3), (27422, 1), (27429, 1), (27430, 1), (27431, 1), (27433, 2), (27437, 1), (27438, 1), (27439, 1), (27442, 2), (27445, 1), (27446, 1), (27447, 1), (27449, 2), (27451, 2), (27453, 1), (27454, 1), (27457, 2), (27458, 2), (27461, 1), (27462, 1), (27463, 1), (27465, 2), (27466, 2), (27469, 1), (27470, 1), (27471, 1), (27478, 1), (27479, 1), (27481, 2), (27482, 2), (27485, 1), (27487, 1), (27491, 2), (27493, 1), (27494, 1), (27497, 2), (27498, 2), (27501, 1), (27502, 1), (27503, 3), (27505, 2), (27506, 2), (27509, 1), (27510, 1), (27511, 1), (27517, 1), (27518, 1), (27519, 1), (27521, 2), (27523, 2), (27526, 1), (27527, 1), (27529, 2), (27533, 1), (27534, 1), (27535, 1), (27537, 2), (27541, 1), (27542, 1), (27543, 1), (27551, 1), (27554, 2), (27555, 2), (27557, 1), (27559, 1), (27565, 3), (27566, 1), (27573, 1), (27574, 1), (27581, 1), (27582, 1), (27583, 1), (27589, 1), (27590, 1), (27591, 1), (27593, 2), (27595, 2), (27597, 1), (27598, 1), (27599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero138F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos138F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck138F

#print axioms MonskyCheck138F.sel_zero138F
#print axioms MonskyCheck138F.sel_pos138F
