/-
  bsd/MonskyCheck28.lean — T39 cycle 356 (goal G82): Monsky's 2-Selmer matrix for squarefree 5401 ≤ n ≤ 5600, by rfl.
  s₂(n) = 0 for 33 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 86 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck28
open MonskyCheck

def zeroList : List Nat := [5401, 5410, 5411, 5419, 5433, 5434, 5435, 5442, 5443, 5451, 5459, 5482, 5483, 5489, 5498, 5505, 5507, 5514, 5515, 5522, 5523, 5529, 5530, 5531, 5538, 5539, 5561, 5563, 5570, 5578, 5579, 5594, 5595]
def posList : List (Nat × Nat) := [(5402, 2), (5403, 2), (5405, 1), (5406, 1), (5407, 1), (5413, 1), (5414, 1), (5417, 2), (5421, 1), (5422, 1), (5423, 1), (5426, 2), (5429, 1), (5430, 1), (5431, 1), (5437, 1), (5438, 1), (5441, 2), (5446, 1), (5447, 1), (5449, 2), (5453, 1), (5455, 1), (5457, 2), (5458, 2), (5461, 1), (5462, 1), (5465, 2), (5466, 2), (5467, 2), (5469, 1), (5470, 1), (5471, 1), (5473, 2), (5474, 2), (5477, 1), (5478, 1), (5479, 1), (5485, 1), (5486, 1), (5487, 1), (5493, 1), (5494, 1), (5495, 1), (5497, 2), (5501, 1), (5502, 1), (5503, 1), (5506, 2), (5509, 1), (5510, 1), (5511, 1), (5513, 2), (5518, 1), (5519, 1), (5521, 2), (5527, 1), (5533, 1), (5534, 1), (5541, 1), (5542, 1), (5543, 1), (5545, 2), (5546, 2), (5549, 1), (5551, 1), (5554, 2), (5555, 2), (5557, 1), (5558, 1), (5559, 1), (5565, 1), (5567, 1), (5569, 2), (5573, 1), (5574, 1), (5581, 1), (5582, 1), (5583, 1), (5585, 2), (5587, 2), (5590, 1), (5591, 1), (5593, 2), (5597, 1), (5599, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero28 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos28 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck28

#print axioms MonskyCheck28.sel_zero28
#print axioms MonskyCheck28.sel_pos28
