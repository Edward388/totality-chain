/-
  bsd/MonskyCheck43F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 8401 ≤ n ≤ 8600, the lists of
  bsd/MonskyCheck43, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero43F   s₂(n) = 0 for every n in zeroList
    sel_pos43F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck43F
open MonskyCheck MonskyFast

def zeroList : List Nat := [8403, 8409, 8417, 8418, 8419, 8426, 8435, 8443, 8457, 8458, 8459, 8466, 8467, 8481, 8483, 8490, 8506, 8507, 8522, 8529, 8530, 8531, 8538, 8539, 8553, 8562, 8563, 8570, 8579, 8587]
def posList : List (Nat × Nat) := [(8401, 2), (8402, 2), (8407, 3), (8411, 2), (8413, 1), (8414, 1), (8421, 1), (8422, 1), (8423, 1), (8429, 1), (8430, 1), (8431, 1), (8434, 2), (8437, 1), (8438, 1), (8439, 1), (8441, 2), (8445, 1), (8446, 3), (8447, 1), (8449, 2), (8453, 1), (8454, 1), (8455, 1), (8461, 1), (8462, 1), (8463, 1), (8465, 2), (8471, 1), (8473, 2), (8474, 2), (8479, 1), (8482, 2), (8485, 1), (8486, 1), (8489, 2), (8491, 2), (8493, 1), (8494, 1), (8495, 1), (8497, 2), (8498, 2), (8499, 2), (8501, 1), (8502, 1), (8503, 1), (8509, 1), (8510, 1), (8511, 1), (8513, 2), (8515, 2), (8517, 1), (8518, 1), (8519, 1), (8521, 2), (8527, 1), (8533, 1), (8534, 3), (8535, 1), (8537, 2), (8542, 1), (8543, 1), (8545, 2), (8546, 2), (8547, 2), (8549, 1), (8551, 1), (8554, 2), (8555, 2), (8557, 1), (8558, 1), (8561, 2), (8565, 1), (8566, 1), (8567, 1), (8569, 2), (8571, 2), (8573, 1), (8574, 1), (8578, 2), (8581, 1), (8582, 1), (8583, 1), (8585, 2), (8589, 1), (8590, 1), (8593, 2), (8594, 2), (8597, 1), (8598, 1), (8599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero43F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos43F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck43F

#print axioms MonskyCheck43F.sel_zero43F
#print axioms MonskyCheck43F.sel_pos43F
