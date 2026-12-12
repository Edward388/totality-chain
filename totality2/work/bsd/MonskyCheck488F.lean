/-
  bsd/MonskyCheck488F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 97401 ≤ n ≤ 97600, the lists of
  bsd/MonskyCheck488, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero488F   s₂(n) = 0 for every n in zeroList
    sel_pos488F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck488F
open MonskyCheck MonskyFast

def zeroList : List Nat := [97401, 97402, 97427, 97442, 97451, 97459, 97466, 97467, 97473, 97481, 97489, 97490, 97499, 97514, 97521, 97523, 97531, 97537, 97547, 97562, 97563, 97570, 97571, 97579, 97586, 97593, 97594]
def posList : List (Nat × Nat) := [(97403, 2), (97406, 1), (97409, 2), (97410, 2), (97411, 2), (97413, 1), (97414, 1), (97415, 1), (97417, 2), (97418, 2), (97419, 2), (97421, 1), (97422, 3), (97423, 1), (97426, 2), (97429, 1), (97430, 1), (97431, 1), (97433, 2), (97435, 2), (97437, 1), (97438, 1), (97439, 1), (97441, 2), (97445, 3), (97446, 1), (97447, 1), (97449, 2), (97453, 1), (97454, 1), (97455, 1), (97457, 4), (97458, 2), (97462, 1), (97463, 1), (97465, 2), (97469, 1), (97471, 1), (97474, 2), (97477, 1), (97478, 1), (97482, 2), (97483, 2), (97485, 1), (97486, 3), (97487, 1), (97491, 2), (97493, 1), (97494, 3), (97495, 1), (97501, 1), (97502, 1), (97503, 1), (97505, 2), (97507, 2), (97509, 1), (97511, 1), (97517, 1), (97518, 1), (97519, 3), (97522, 2), (97527, 1), (97529, 4), (97530, 2), (97534, 1), (97535, 1), (97538, 2), (97539, 2), (97541, 1), (97543, 3), (97545, 2), (97546, 4), (97549, 1), (97553, 2), (97554, 2), (97555, 2), (97557, 1), (97558, 1), (97561, 2), (97565, 1), (97566, 1), (97567, 1), (97573, 1), (97574, 1), (97577, 2), (97581, 1), (97582, 3), (97583, 1), (97585, 2), (97589, 1), (97590, 1), (97591, 1), (97595, 2), (97597, 1), (97598, 1), (97599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero488F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos488F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck488F

#print axioms MonskyCheck488F.sel_zero488F
#print axioms MonskyCheck488F.sel_pos488F
