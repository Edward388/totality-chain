/-
  bsd/MonskyCheck178F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 35401 ≤ n ≤ 35600, the lists of
  bsd/MonskyCheck178, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero178F   s₂(n) = 0 for every n in zeroList
    sel_pos178F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck178F
open MonskyCheck MonskyFast

def zeroList : List Nat := [35402, 35403, 35410, 35417, 35419, 35435, 35441, 35459, 35473, 35481, 35491, 35497, 35498, 35507, 35515, 35530, 35531, 35538, 35546, 35553, 35554, 35555, 35561, 35563, 35570, 35578, 35579, 35585]
def posList : List (Nat × Nat) := [(35401, 2), (35405, 1), (35407, 1), (35409, 2), (35411, 2), (35413, 1), (35414, 1), (35418, 2), (35421, 1), (35422, 3), (35423, 1), (35426, 2), (35429, 1), (35430, 1), (35431, 1), (35434, 2), (35437, 1), (35438, 1), (35439, 1), (35445, 1), (35446, 1), (35447, 1), (35449, 2), (35454, 1), (35455, 1), (35457, 2), (35458, 2), (35461, 1), (35462, 1), (35463, 1), (35465, 4), (35466, 2), (35467, 2), (35470, 1), (35471, 1), (35474, 2), (35477, 3), (35479, 3), (35482, 2), (35483, 4), (35485, 1), (35486, 1), (35489, 2), (35493, 1), (35494, 1), (35495, 1), (35499, 2), (35501, 1), (35502, 3), (35503, 1), (35506, 4), (35509, 1), (35510, 1), (35511, 1), (35513, 4), (35517, 1), (35518, 1), (35519, 1), (35521, 2), (35522, 2), (35526, 1), (35527, 1), (35529, 2), (35533, 1), (35534, 1), (35535, 1), (35537, 2), (35539, 2), (35542, 1), (35543, 1), (35545, 2), (35549, 1), (35551, 3), (35558, 1), (35562, 2), (35565, 1), (35566, 1), (35567, 1), (35569, 2), (35571, 2), (35573, 1), (35581, 1), (35582, 1), (35583, 1), (35587, 2), (35589, 1), (35590, 1), (35591, 1), (35593, 2), (35597, 1), (35598, 1), (35599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero178F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos178F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck178F

#print axioms MonskyCheck178F.sel_zero178F
#print axioms MonskyCheck178F.sel_pos178F
