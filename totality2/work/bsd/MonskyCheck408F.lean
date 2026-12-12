/-
  bsd/MonskyCheck408F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 81401 ≤ n ≤ 81600, the lists of
  bsd/MonskyCheck408, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero408F   s₂(n) = 0 for every n in zeroList
    sel_pos408F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck408F
open MonskyCheck MonskyFast

def zeroList : List Nat := [81402, 81410, 81411, 81417, 81418, 81435, 81442, 81443, 81451, 81467, 81474, 81482, 81491, 81506, 81507, 81514, 81515, 81521, 81523, 81530, 81537, 81538, 81539, 81545, 81546, 81547, 81555, 81563, 81570, 81571, 81578, 81593]
def posList : List (Nat × Nat) := [(81401, 2), (81403, 4), (81406, 1), (81407, 1), (81409, 2), (81413, 1), (81415, 1), (81419, 2), (81421, 1), (81422, 1), (81426, 2), (81427, 2), (81429, 1), (81430, 1), (81431, 1), (81434, 2), (81437, 1), (81439, 1), (81445, 1), (81446, 3), (81447, 1), (81449, 2), (81453, 1), (81454, 1), (81455, 1), (81457, 2), (81462, 1), (81463, 1), (81465, 2), (81469, 3), (81470, 1), (81471, 3), (81473, 2), (81478, 1), (81479, 1), (81481, 4), (81483, 2), (81485, 1), (81489, 2), (81490, 2), (81493, 1), (81494, 1), (81497, 2), (81499, 2), (81501, 1), (81502, 1), (81503, 1), (81505, 2), (81509, 1), (81510, 1), (81511, 1), (81517, 1), (81518, 1), (81519, 3), (81526, 1), (81527, 1), (81529, 2), (81533, 1), (81534, 1), (81535, 1), (81541, 1), (81542, 1), (81543, 1), (81551, 1), (81553, 2), (81557, 1), (81559, 1), (81561, 2), (81562, 2), (81565, 1), (81566, 3), (81569, 2), (81573, 1), (81574, 1), (81579, 2), (81581, 1), (81582, 1), (81583, 1), (81587, 2), (81589, 1), (81590, 1), (81591, 1), (81595, 2), (81597, 1), (81598, 1), (81599, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero408F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos408F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck408F

#print axioms MonskyCheck408F.sel_zero408F
#print axioms MonskyCheck408F.sel_pos408F
