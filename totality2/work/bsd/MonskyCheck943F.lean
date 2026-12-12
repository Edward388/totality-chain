/-
  bsd/MonskyCheck943F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 188401 ≤ n ≤ 188600, the lists of
  bsd/MonskyCheck943, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero943F   s₂(n) = 0 for every n in zeroList
    sel_pos943F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck943F
open MonskyCheck MonskyFast

def zeroList : List Nat := [188403, 188409, 188410, 188426, 188427, 188441, 188443, 188457, 188458, 188459, 188466, 188467, 188481, 188483, 188491, 188499, 188506, 188507, 188515, 188522, 188530, 188537, 188539, 188545, 188553, 188554, 188555, 188562, 188563, 188570, 188578, 188579, 188594]
def posList : List (Nat × Nat) := [(188401, 2), (188402, 2), (188407, 1), (188411, 2), (188413, 1), (188414, 1), (188417, 2), (188418, 2), (188419, 2), (188421, 1), (188422, 1), (188423, 1), (188429, 3), (188430, 1), (188431, 1), (188434, 2), (188437, 1), (188438, 1), (188439, 1), (188445, 1), (188446, 1), (188447, 1), (188449, 2), (188453, 1), (188455, 1), (188461, 1), (188462, 1), (188463, 1), (188465, 2), (188470, 3), (188471, 1), (188473, 2), (188474, 2), (188477, 3), (188479, 1), (188482, 2), (188485, 1), (188486, 3), (188489, 2), (188490, 2), (188493, 1), (188494, 3), (188495, 1), (188497, 4), (188501, 1), (188502, 1), (188509, 1), (188510, 1), (188511, 1), (188513, 2), (188517, 1), (188519, 1), (188521, 2), (188526, 1), (188527, 1), (188529, 2), (188531, 2), (188533, 1), (188534, 3), (188535, 1), (188542, 1), (188543, 3), (188546, 2), (188547, 2), (188549, 1), (188551, 1), (188557, 1), (188558, 1), (188561, 4), (188565, 1), (188566, 1), (188567, 1), (188569, 2), (188571, 2), (188573, 1), (188574, 1), (188581, 3), (188582, 1), (188583, 1), (188585, 2), (188587, 2), (188589, 1), (188590, 1), (188591, 1), (188593, 2), (188597, 3), (188599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero943F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos943F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck943F

#print axioms MonskyCheck943F.sel_zero943F
#print axioms MonskyCheck943F.sel_pos943F
