/-
  bsd/MonskyCheck1053F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 210401 ≤ n ≤ 210600, the lists of
  bsd/MonskyCheck1053, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero1053F   s₂(n) = 0 for every n in zeroList
    sel_pos1053F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck1053F
open MonskyCheck MonskyFast

def zeroList : List Nat := [210403, 210417, 210418, 210426, 210433, 210441, 210443, 210458, 210467, 210489, 210491, 210498, 210499, 210506, 210514, 210522, 210523, 210529, 210530, 210538, 210547, 210554, 210562, 210571, 210577, 210578, 210585, 210586, 210587, 210594, 210595]
def posList : List (Nat × Nat) := [(210401, 2), (210407, 1), (210409, 4), (210410, 2), (210413, 1), (210414, 1), (210415, 1), (210421, 1), (210422, 1), (210423, 1), (210427, 2), (210430, 1), (210431, 1), (210434, 2), (210435, 2), (210437, 1), (210439, 1), (210442, 2), (210445, 3), (210446, 1), (210449, 2), (210451, 2), (210453, 1), (210454, 1), (210457, 2), (210461, 1), (210462, 1), (210466, 2), (210469, 1), (210470, 1), (210471, 1), (210473, 2), (210477, 1), (210478, 1), (210479, 1), (210481, 2), (210482, 2), (210485, 1), (210486, 1), (210487, 1), (210490, 2), (210493, 3), (210494, 1), (210495, 1), (210497, 2), (210502, 1), (210503, 1), (210505, 2), (210507, 2), (210509, 1), (210511, 1), (210513, 2), (210515, 2), (210517, 1), (210518, 1), (210521, 2), (210526, 1), (210527, 1), (210531, 2), (210533, 1), (210534, 3), (210535, 1), (210539, 2), (210541, 3), (210543, 1), (210545, 2), (210549, 1), (210551, 1), (210557, 1), (210558, 1), (210559, 1), (210561, 2), (210563, 2), (210565, 1), (210566, 1), (210567, 3), (210569, 2), (210570, 2), (210579, 2), (210581, 3), (210583, 3), (210589, 1), (210590, 1), (210593, 2), (210597, 1), (210598, 1), (210599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero1053F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos1053F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck1053F

#print axioms MonskyCheck1053F.sel_zero1053F
#print axioms MonskyCheck1053F.sel_pos1053F
