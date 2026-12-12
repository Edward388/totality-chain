/-
  bsd/MonskyCheck183F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 36401 ≤ n ≤ 36600, the lists of
  bsd/MonskyCheck183, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero183F   s₂(n) = 0 for every n in zeroList
    sel_pos183F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck183F
open MonskyCheck MonskyFast

def zeroList : List Nat := [36402, 36410, 36418, 36419, 36426, 36443, 36451, 36458, 36465, 36467, 36474, 36483, 36489, 36491, 36499, 36506, 36507, 36515, 36521, 36523, 36530, 36538, 36539, 36546, 36553, 36555, 36561, 36562, 36563, 36571, 36579, 36587, 36593, 36595]
def posList : List (Nat × Nat) := [(36401, 4), (36403, 2), (36406, 1), (36409, 2), (36411, 2), (36413, 1), (36415, 1), (36417, 2), (36422, 1), (36427, 2), (36429, 1), (36430, 1), (36431, 3), (36433, 2), (36434, 2), (36435, 2), (36437, 1), (36438, 3), (36439, 1), (36442, 2), (36445, 1), (36446, 1), (36447, 1), (36449, 2), (36453, 1), (36454, 1), (36455, 1), (36457, 2), (36462, 1), (36463, 3), (36466, 2), (36469, 1), (36470, 1), (36471, 1), (36473, 2), (36478, 1), (36479, 1), (36482, 2), (36485, 1), (36487, 1), (36490, 2), (36493, 1), (36494, 1), (36497, 2), (36498, 2), (36502, 1), (36503, 1), (36509, 1), (36510, 1), (36511, 1), (36514, 2), (36519, 3), (36526, 1), (36527, 1), (36529, 2), (36533, 1), (36534, 1), (36535, 1), (36537, 2), (36541, 1), (36543, 3), (36545, 2), (36547, 2), (36551, 1), (36557, 1), (36559, 1), (36565, 1), (36566, 1), (36569, 2), (36570, 2), (36573, 1), (36574, 1), (36577, 2), (36578, 2), (36581, 3), (36582, 1), (36583, 1), (36586, 2), (36589, 1), (36590, 1), (36591, 1), (36597, 1), (36598, 1), (36599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero183F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos183F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck183F

#print axioms MonskyCheck183F.sel_zero183F
#print axioms MonskyCheck183F.sel_pos183F
