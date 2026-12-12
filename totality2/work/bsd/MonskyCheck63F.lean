/-
  bsd/MonskyCheck63F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 12401 ≤ n ≤ 12600, the lists of
  bsd/MonskyCheck63, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero63F   s₂(n) = 0 for every n in zeroList
    sel_pos63F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck63F
open MonskyCheck MonskyFast

def zeroList : List Nat := [12403, 12410, 12417, 12419, 12441, 12442, 12449, 12451, 12458, 12467, 12489, 12491, 12498, 12507, 12515, 12521, 12529, 12530, 12538, 12539, 12547, 12554, 12561, 12562, 12571, 12578, 12579, 12586, 12594]
def posList : List (Nat × Nat) := [(12401, 2), (12405, 1), (12406, 1), (12407, 1), (12409, 2), (12413, 1), (12414, 1), (12415, 3), (12418, 2), (12421, 1), (12422, 1), (12423, 1), (12426, 2), (12430, 1), (12431, 1), (12433, 2), (12434, 2), (12435, 2), (12437, 1), (12439, 1), (12443, 2), (12445, 1), (12453, 1), (12454, 1), (12455, 1), (12457, 2), (12459, 2), (12461, 3), (12462, 1), (12466, 2), (12469, 3), (12470, 1), (12471, 1), (12473, 2), (12477, 1), (12478, 1), (12479, 1), (12481, 2), (12485, 1), (12486, 1), (12487, 1), (12490, 2), (12494, 1), (12497, 2), (12499, 2), (12502, 1), (12503, 1), (12505, 4), (12509, 1), (12511, 1), (12513, 2), (12514, 2), (12517, 1), (12518, 1), (12522, 2), (12523, 2), (12526, 1), (12527, 1), (12531, 2), (12533, 1), (12534, 3), (12535, 1), (12541, 1), (12542, 1), (12543, 1), (12545, 2), (12549, 1), (12551, 1), (12553, 2), (12557, 1), (12558, 1), (12559, 1), (12563, 2), (12565, 1), (12566, 1), (12567, 1), (12569, 2), (12570, 2), (12574, 1), (12577, 2), (12581, 1), (12583, 1), (12585, 2), (12587, 2), (12589, 1), (12590, 1), (12595, 2), (12597, 1), (12598, 1), (12599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero63F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos63F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck63F

#print axioms MonskyCheck63F.sel_zero63F
#print axioms MonskyCheck63F.sel_pos63F
