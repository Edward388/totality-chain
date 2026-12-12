/-
  bsd/MonskyCheck133F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 26401 ≤ n ≤ 26600, the lists of
  bsd/MonskyCheck133, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero133F   s₂(n) = 0 for every n in zeroList
    sel_pos133F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck133F
open MonskyCheck MonskyFast

def zeroList : List Nat := [26402, 26409, 26410, 26418, 26419, 26435, 26457, 26458, 26459, 26466, 26481, 26490, 26507, 26515, 26521, 26522, 26529, 26530, 26538, 26539, 26546, 26547, 26553, 26554, 26555, 26562, 26563, 26570, 26571, 26579, 26587]
def posList : List (Nat × Nat) := [(26401, 2), (26403, 2), (26405, 3), (26407, 1), (26413, 1), (26414, 1), (26417, 2), (26421, 1), (26422, 1), (26423, 1), (26426, 2), (26427, 2), (26429, 1), (26430, 1), (26431, 1), (26434, 2), (26437, 1), (26438, 1), (26439, 1), (26441, 4), (26443, 2), (26445, 1), (26446, 1), (26447, 1), (26449, 2), (26453, 1), (26454, 1), (26455, 1), (26461, 1), (26462, 1), (26463, 1), (26465, 2), (26467, 2), (26470, 1), (26471, 1), (26473, 2), (26474, 2), (26477, 1), (26479, 1), (26482, 2), (26483, 2), (26485, 1), (26486, 1), (26489, 2), (26491, 2), (26493, 1), (26494, 1), (26495, 1), (26497, 2), (26498, 2), (26501, 1), (26502, 1), (26503, 1), (26506, 2), (26510, 1), (26511, 1), (26513, 2), (26517, 1), (26518, 1), (26519, 3), (26526, 1), (26527, 3), (26531, 2), (26534, 1), (26535, 1), (26537, 2), (26542, 3), (26543, 1), (26545, 2), (26549, 1), (26551, 1), (26557, 1), (26561, 2), (26565, 3), (26566, 1), (26567, 3), (26573, 1), (26574, 1), (26578, 2), (26581, 1), (26582, 1), (26583, 1), (26585, 2), (26589, 1), (26590, 1), (26591, 1), (26593, 2), (26594, 2), (26597, 1), (26598, 1), (26599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero133F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos133F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck133F

#print axioms MonskyCheck133F.sel_zero133F
#print axioms MonskyCheck133F.sel_pos133F
