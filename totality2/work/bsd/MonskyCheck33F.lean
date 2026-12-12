/-
  bsd/MonskyCheck33F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 6401 ≤ n ≤ 6600, the lists of
  bsd/MonskyCheck33, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero33F   s₂(n) = 0 for every n in zeroList
    sel_pos33F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck33F
open MonskyCheck MonskyFast

def zeroList : List Nat := [6403, 6427, 6442, 6443, 6451, 6457, 6458, 6459, 6466, 6474, 6490, 6491, 6499, 6506, 6513, 6515, 6522, 6523, 6530, 6537, 6538, 6546, 6547, 6554, 6563, 6571, 6578, 6586, 6587, 6593]
def posList : List (Nat × Nat) := [(6401, 2), (6402, 2), (6405, 1), (6406, 1), (6407, 1), (6409, 2), (6410, 2), (6411, 2), (6414, 1), (6415, 1), (6418, 2), (6421, 1), (6423, 1), (6429, 1), (6430, 1), (6431, 1), (6433, 2), (6434, 2), (6437, 1), (6438, 1), (6439, 1), (6441, 2), (6445, 3), (6446, 1), (6447, 1), (6449, 2), (6454, 1), (6455, 1), (6461, 1), (6463, 1), (6465, 2), (6467, 2), (6469, 1), (6470, 1), (6473, 2), (6477, 1), (6478, 1), (6479, 1), (6481, 2), (6482, 2), (6483, 2), (6485, 1), (6486, 3), (6487, 1), (6493, 1), (6494, 3), (6495, 1), (6497, 4), (6501, 1), (6502, 1), (6503, 1), (6505, 2), (6509, 1), (6510, 1), (6511, 3), (6514, 2), (6518, 1), (6519, 1), (6521, 2), (6526, 1), (6527, 1), (6529, 2), (6531, 2), (6533, 1), (6535, 1), (6539, 2), (6541, 1), (6542, 1), (6545, 2), (6549, 1), (6551, 1), (6553, 2), (6555, 2), (6557, 1), (6558, 1), (6559, 1), (6562, 2), (6565, 3), (6567, 1), (6569, 2), (6573, 1), (6574, 1), (6577, 2), (6581, 1), (6582, 1), (6583, 1), (6585, 2), (6589, 1), (6590, 1), (6594, 2), (6595, 2), (6598, 1), (6599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero33F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos33F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck33F

#print axioms MonskyCheck33F.sel_zero33F
#print axioms MonskyCheck33F.sel_pos33F
