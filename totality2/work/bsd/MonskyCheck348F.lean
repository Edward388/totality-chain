/-
  bsd/MonskyCheck348F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 69401 ≤ n ≤ 69600, the lists of
  bsd/MonskyCheck348, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero348F   s₂(n) = 0 for every n in zeroList
    sel_pos348F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck348F
open MonskyCheck MonskyFast

def zeroList : List Nat := [69402, 69403, 69410, 69411, 69419, 69427, 69434, 69441, 69451, 69467, 69474, 69490, 69491, 69499, 69514, 69515, 69521, 69522, 69523, 69537, 69539, 69545, 69546, 69547, 69553, 69554, 69555, 69562, 69563, 69571, 69578, 69586, 69594]
def posList : List (Nat × Nat) := [(69401, 2), (69405, 1), (69406, 1), (69407, 1), (69409, 2), (69413, 1), (69414, 3), (69415, 1), (69418, 2), (69421, 1), (69422, 3), (69423, 3), (69429, 1), (69430, 1), (69431, 1), (69437, 1), (69438, 1), (69439, 1), (69442, 2), (69443, 2), (69445, 1), (69446, 1), (69447, 1), (69449, 2), (69455, 1), (69457, 2), (69458, 2), (69461, 1), (69463, 1), (69465, 2), (69466, 2), (69469, 1), (69470, 1), (69473, 2), (69477, 1), (69478, 1), (69479, 1), (69481, 2), (69483, 2), (69485, 3), (69486, 1), (69487, 1), (69493, 1), (69494, 1), (69495, 1), (69497, 2), (69501, 1), (69502, 1), (69503, 1), (69505, 2), (69506, 2), (69509, 3), (69510, 1), (69511, 1), (69513, 2), (69517, 1), (69518, 1), (69519, 1), (69526, 1), (69527, 1), (69529, 2), (69530, 2), (69533, 1), (69535, 1), (69538, 2), (69541, 3), (69542, 1), (69549, 1), (69551, 1), (69557, 1), (69558, 3), (69559, 1), (69565, 1), (69566, 1), (69567, 1), (69569, 4), (69573, 3), (69574, 3), (69577, 4), (69581, 3), (69582, 1), (69583, 1), (69585, 2), (69587, 2), (69589, 3), (69590, 1), (69591, 1), (69593, 2), (69595, 2), (69598, 1), (69599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero348F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos348F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck348F

#print axioms MonskyCheck348F.sel_zero348F
#print axioms MonskyCheck348F.sel_pos348F
