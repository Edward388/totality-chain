/-
  bsd/MonskyCheck98F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 19401 ≤ n ≤ 19600, the lists of
  bsd/MonskyCheck98, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero98F   s₂(n) = 0 for every n in zeroList
    sel_pos98F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck98F
open MonskyCheck MonskyFast

def zeroList : List Nat := [19403, 19410, 19418, 19419, 19426, 19427, 19434, 19459, 19466, 19473, 19474, 19483, 19490, 19497, 19498, 19499, 19505, 19506, 19507, 19515, 19522, 19523, 19529, 19531, 19545, 19546, 19547, 19554, 19562, 19563, 19570, 19571, 19578]
def posList : List (Nat × Nat) := [(19401, 2), (19402, 2), (19405, 3), (19406, 1), (19407, 1), (19409, 2), (19411, 2), (19414, 1), (19415, 1), (19417, 2), (19421, 1), (19423, 1), (19429, 1), (19430, 1), (19433, 2), (19437, 1), (19438, 1), (19439, 1), (19441, 2), (19442, 2), (19443, 2), (19445, 3), (19446, 1), (19447, 1), (19451, 2), (19454, 1), (19455, 1), (19457, 2), (19461, 1), (19462, 1), (19463, 1), (19465, 2), (19469, 1), (19470, 1), (19471, 1), (19477, 1), (19478, 1), (19479, 1), (19482, 2), (19486, 1), (19487, 1), (19489, 2), (19491, 2), (19493, 3), (19495, 1), (19501, 1), (19509, 1), (19510, 1), (19511, 1), (19513, 2), (19514, 2), (19517, 3), (19518, 1), (19519, 1), (19526, 1), (19527, 1), (19533, 1), (19534, 1), (19535, 1), (19537, 2), (19538, 2), (19541, 1), (19542, 1), (19543, 1), (19549, 3), (19553, 2), (19555, 2), (19558, 3), (19559, 1), (19561, 2), (19565, 1), (19567, 1), (19569, 2), (19574, 1), (19577, 2), (19579, 2), (19581, 1), (19582, 1), (19583, 1), (19585, 2), (19586, 2), (19587, 2), (19589, 1), (19590, 1), (19591, 1), (19594, 2), (19595, 2), (19597, 1), (19598, 1), (19599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero98F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos98F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck98F

#print axioms MonskyCheck98F.sel_zero98F
#print axioms MonskyCheck98F.sel_pos98F
