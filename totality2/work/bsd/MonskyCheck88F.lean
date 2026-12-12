/-
  bsd/MonskyCheck88F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 17401 ≤ n ≤ 17600, the lists of
  bsd/MonskyCheck88, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero88F   s₂(n) = 0 for every n in zeroList
    sel_pos88F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck88F
open MonskyCheck MonskyFast

def zeroList : List Nat := [17403, 17409, 17410, 17411, 17419, 17434, 17441, 17443, 17465, 17466, 17467, 17481, 17482, 17483, 17491, 17499, 17507, 17513, 17529, 17530, 17531, 17537, 17539, 17547, 17553, 17554, 17563, 17578, 17579, 17587, 17594]
def posList : List (Nat × Nat) := [(17401, 2), (17402, 4), (17413, 1), (17414, 1), (17417, 2), (17418, 2), (17421, 1), (17422, 3), (17423, 1), (17426, 2), (17427, 2), (17429, 1), (17430, 1), (17431, 1), (17435, 2), (17437, 3), (17438, 1), (17439, 1), (17445, 1), (17446, 1), (17447, 1), (17449, 2), (17453, 1), (17454, 1), (17455, 1), (17458, 2), (17459, 2), (17461, 1), (17462, 1), (17463, 1), (17470, 1), (17471, 1), (17473, 2), (17474, 2), (17477, 1), (17479, 1), (17485, 3), (17486, 1), (17489, 2), (17490, 2), (17494, 1), (17495, 1), (17497, 2), (17498, 2), (17501, 1), (17502, 1), (17503, 3), (17506, 2), (17509, 1), (17510, 1), (17511, 1), (17515, 2), (17517, 1), (17518, 1), (17519, 1), (17521, 2), (17522, 2), (17526, 1), (17527, 1), (17533, 1), (17534, 1), (17535, 1), (17538, 2), (17543, 1), (17546, 2), (17549, 1), (17551, 1), (17555, 2), (17557, 1), (17558, 1), (17561, 4), (17562, 2), (17565, 1), (17566, 1), (17567, 1), (17569, 2), (17570, 2), (17571, 2), (17573, 1), (17574, 1), (17581, 1), (17582, 1), (17583, 1), (17585, 2), (17589, 1), (17590, 1), (17593, 2), (17597, 1), (17598, 1), (17599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero88F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos88F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck88F

#print axioms MonskyCheck88F.sel_zero88F
#print axioms MonskyCheck88F.sel_pos88F
