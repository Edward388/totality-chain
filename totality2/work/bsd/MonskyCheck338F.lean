/-
  bsd/MonskyCheck338F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 67401 ≤ n ≤ 67600, the lists of
  bsd/MonskyCheck338, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero338F   s₂(n) = 0 for every n in zeroList
    sel_pos338F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck338F
open MonskyCheck MonskyFast

def zeroList : List Nat := [67411, 67418, 67427, 67434, 67435, 67441, 67443, 67449, 67458, 67465, 67467, 67474, 67497, 67498, 67499, 67505, 67506, 67514, 67515, 67521, 67523, 67530, 67531, 67546, 67547, 67553, 67562, 67570, 67578, 67579, 67585, 67593, 67594]
def posList : List (Nat × Nat) := [(67402, 2), (67403, 2), (67405, 1), (67406, 1), (67407, 1), (67409, 2), (67413, 1), (67414, 1), (67415, 1), (67417, 2), (67421, 1), (67422, 1), (67423, 3), (67426, 2), (67429, 1), (67430, 1), (67433, 2), (67438, 3), (67439, 1), (67442, 2), (67445, 3), (67447, 1), (67451, 2), (67453, 1), (67454, 1), (67457, 2), (67459, 2), (67461, 1), (67462, 1), (67463, 1), (67466, 2), (67469, 1), (67470, 1), (67471, 1), (67477, 1), (67478, 1), (67479, 1), (67481, 2), (67483, 2), (67485, 1), (67486, 1), (67487, 3), (67489, 2), (67490, 2), (67493, 1), (67494, 1), (67495, 1), (67501, 1), (67502, 1), (67503, 1), (67510, 1), (67511, 1), (67513, 2), (67517, 1), (67519, 1), (67526, 1), (67529, 2), (67533, 1), (67534, 1), (67535, 3), (67537, 2), (67538, 2), (67539, 2), (67541, 1), (67542, 3), (67543, 1), (67549, 1), (67551, 1), (67555, 2), (67557, 3), (67558, 3), (67559, 1), (67561, 2), (67565, 1), (67566, 1), (67567, 1), (67569, 2), (67573, 1), (67574, 1), (67577, 2), (67582, 1), (67583, 1), (67586, 2), (67587, 2), (67589, 1), (67591, 1), (67595, 2), (67597, 1), (67598, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero338F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos338F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck338F

#print axioms MonskyCheck338F.sel_zero338F
#print axioms MonskyCheck338F.sel_pos338F
