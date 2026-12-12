/-
  bsd/MonskyCheck468F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 93401 ≤ n ≤ 93600, the lists of
  bsd/MonskyCheck468, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero468F   s₂(n) = 0 for every n in zeroList
    sel_pos468F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck468F
open MonskyCheck MonskyFast

def zeroList : List Nat := [93410, 93417, 93418, 93419, 93426, 93427, 93434, 93441, 93442, 93458, 93466, 93467, 93473, 93489, 93490, 93491, 93498, 93507, 93513, 93514, 93523, 93554, 93561, 93563, 93577, 93579, 93594]
def posList : List (Nat × Nat) := [(93401, 2), (93403, 2), (93405, 1), (93406, 1), (93407, 1), (93409, 2), (93413, 3), (93414, 1), (93415, 1), (93421, 1), (93422, 3), (93423, 1), (93430, 1), (93431, 1), (93433, 2), (93435, 2), (93437, 1), (93439, 1), (93445, 1), (93446, 1), (93449, 2), (93451, 2), (93453, 1), (93454, 1), (93455, 1), (93459, 2), (93461, 1), (93462, 1), (93463, 1), (93469, 1), (93470, 1), (93471, 1), (93477, 1), (93478, 3), (93479, 1), (93481, 2), (93482, 2), (93485, 1), (93486, 1), (93487, 1), (93493, 1), (93494, 1), (93495, 1), (93497, 2), (93502, 1), (93503, 1), (93505, 2), (93506, 2), (93509, 3), (93511, 1), (93515, 2), (93517, 1), (93518, 1), (93521, 2), (93522, 2), (93526, 1), (93527, 3), (93529, 2), (93530, 2), (93531, 2), (93534, 1), (93535, 3), (93538, 2), (93539, 2), (93542, 1), (93543, 1), (93545, 2), (93547, 2), (93549, 1), (93551, 1), (93553, 2), (93557, 1), (93558, 1), (93559, 1), (93562, 2), (93565, 1), (93566, 1), (93567, 1), (93569, 2), (93570, 2), (93571, 2), (93574, 1), (93578, 2), (93581, 1), (93583, 1), (93585, 2), (93586, 4), (93587, 2), (93589, 1), (93593, 2), (93595, 2), (93597, 1), (93598, 1), (93599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero468F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos468F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck468F

#print axioms MonskyCheck468F.sel_zero468F
#print axioms MonskyCheck468F.sel_pos468F
