/-
  bsd/MonskyCheck28F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 5401 ≤ n ≤ 5600, the lists of
  bsd/MonskyCheck28, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero28F   s₂(n) = 0 for every n in zeroList
    sel_pos28F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck28F
open MonskyCheck MonskyFast

def zeroList : List Nat := [5401, 5410, 5411, 5419, 5433, 5434, 5435, 5442, 5443, 5451, 5459, 5482, 5483, 5489, 5498, 5505, 5507, 5514, 5515, 5522, 5523, 5529, 5530, 5531, 5538, 5539, 5561, 5563, 5570, 5578, 5579, 5594, 5595]
def posList : List (Nat × Nat) := [(5402, 2), (5403, 2), (5405, 1), (5406, 1), (5407, 1), (5413, 1), (5414, 1), (5417, 2), (5421, 1), (5422, 1), (5423, 1), (5426, 2), (5429, 1), (5430, 1), (5431, 1), (5437, 1), (5438, 1), (5441, 2), (5446, 1), (5447, 1), (5449, 2), (5453, 1), (5455, 1), (5457, 2), (5458, 2), (5461, 1), (5462, 1), (5465, 2), (5466, 2), (5467, 2), (5469, 1), (5470, 1), (5471, 1), (5473, 2), (5474, 2), (5477, 1), (5478, 1), (5479, 1), (5485, 1), (5486, 1), (5487, 1), (5493, 1), (5494, 1), (5495, 1), (5497, 2), (5501, 1), (5502, 1), (5503, 1), (5506, 2), (5509, 1), (5510, 1), (5511, 1), (5513, 2), (5518, 1), (5519, 1), (5521, 2), (5527, 1), (5533, 1), (5534, 1), (5541, 1), (5542, 1), (5543, 1), (5545, 2), (5546, 2), (5549, 1), (5551, 1), (5554, 2), (5555, 2), (5557, 1), (5558, 1), (5559, 1), (5565, 1), (5567, 1), (5569, 2), (5573, 1), (5574, 1), (5581, 1), (5582, 1), (5583, 1), (5585, 2), (5587, 2), (5590, 1), (5591, 1), (5593, 2), (5597, 1), (5599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero28F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos28F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck28F

#print axioms MonskyCheck28F.sel_zero28F
#print axioms MonskyCheck28F.sel_pos28F
