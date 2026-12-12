/-
  bsd/MonskyCheck158F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 31401 ≤ n ≤ 31600, the lists of
  bsd/MonskyCheck158, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero158F   s₂(n) = 0 for every n in zeroList
    sel_pos158F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck158F
open MonskyCheck MonskyFast

def zeroList : List Nat := [31402, 31403, 31411, 31426, 31427, 31435, 31443, 31451, 31457, 31459, 31465, 31466, 31467, 31497, 31498, 31499, 31521, 31523, 31530, 31531, 31538, 31546, 31547, 31553, 31562, 31570, 31571, 31577, 31578, 31587, 31593, 31594]
def posList : List (Nat × Nat) := [(31405, 1), (31406, 1), (31413, 1), (31414, 3), (31415, 1), (31417, 2), (31418, 2), (31421, 3), (31422, 1), (31429, 3), (31430, 3), (31431, 1), (31438, 1), (31439, 1), (31441, 2), (31442, 2), (31445, 1), (31447, 1), (31449, 2), (31453, 1), (31454, 1), (31461, 1), (31462, 1), (31463, 1), (31469, 1), (31470, 1), (31471, 1), (31474, 2), (31477, 1), (31478, 1), (31479, 1), (31481, 2), (31483, 2), (31485, 1), (31486, 1), (31489, 2), (31490, 2), (31493, 1), (31494, 1), (31495, 1), (31502, 1), (31503, 1), (31505, 2), (31506, 2), (31510, 1), (31511, 1), (31513, 2), (31514, 2), (31515, 2), (31517, 1), (31519, 1), (31522, 2), (31526, 3), (31529, 4), (31533, 1), (31534, 1), (31535, 1), (31537, 2), (31539, 2), (31541, 1), (31542, 1), (31543, 1), (31549, 1), (31551, 1), (31555, 2), (31557, 1), (31558, 1), (31559, 1), (31561, 2), (31565, 1), (31566, 1), (31567, 1), (31569, 2), (31573, 1), (31574, 1), (31579, 2), (31582, 1), (31583, 1), (31585, 2), (31586, 2), (31589, 1), (31591, 1), (31595, 4), (31597, 1), (31598, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero158F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos158F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck158F

#print axioms MonskyCheck158F.sel_zero158F
#print axioms MonskyCheck158F.sel_pos158F
