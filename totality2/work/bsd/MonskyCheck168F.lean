/-
  bsd/MonskyCheck168F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 33401 ≤ n ≤ 33600, the lists of
  bsd/MonskyCheck168, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero168F   s₂(n) = 0 for every n in zeroList
    sel_pos168F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck168F
open MonskyCheck MonskyFast

def zeroList : List Nat := [33402, 33403, 33410, 33427, 33433, 33434, 33443, 33449, 33465, 33466, 33473, 33482, 33497, 33499, 33506, 33513, 33514, 33515, 33522, 33531, 33539, 33547, 33554, 33555, 33562, 33563, 33571, 33587]
def posList : List (Nat × Nat) := [(33401, 2), (33405, 1), (33406, 1), (33407, 1), (33409, 2), (33411, 2), (33413, 1), (33414, 3), (33415, 3), (33419, 2), (33421, 1), (33422, 1), (33423, 1), (33429, 1), (33430, 1), (33431, 1), (33437, 3), (33438, 1), (33439, 3), (33441, 2), (33442, 2), (33445, 3), (33446, 1), (33447, 1), (33451, 2), (33454, 1), (33455, 1), (33457, 2), (33458, 2), (33459, 2), (33461, 1), (33463, 1), (33469, 1), (33470, 1), (33474, 2), (33477, 1), (33478, 3), (33479, 1), (33481, 2), (33483, 2), (33485, 3), (33486, 1), (33487, 1), (33490, 2), (33491, 2), (33493, 1), (33494, 1), (33495, 1), (33501, 1), (33502, 1), (33503, 1), (33505, 2), (33509, 1), (33510, 1), (33511, 3), (33518, 1), (33519, 1), (33521, 2), (33523, 2), (33526, 1), (33527, 1), (33529, 2), (33530, 2), (33533, 1), (33535, 1), (33537, 2), (33538, 4), (33541, 3), (33542, 1), (33545, 2), (33546, 2), (33549, 1), (33551, 1), (33553, 2), (33557, 1), (33558, 1), (33559, 1), (33566, 1), (33567, 1), (33569, 2), (33574, 1), (33577, 2), (33578, 2), (33581, 1), (33582, 1), (33583, 1), (33585, 2), (33586, 2), (33589, 1), (33590, 1), (33591, 1), (33593, 2), (33594, 2), (33595, 2), (33598, 1), (33599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero168F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos168F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck168F

#print axioms MonskyCheck168F.sel_zero168F
#print axioms MonskyCheck168F.sel_pos168F
