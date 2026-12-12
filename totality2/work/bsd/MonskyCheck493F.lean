/-
  bsd/MonskyCheck493F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 98401 ≤ n ≤ 98600, the lists of
  bsd/MonskyCheck493, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero493F   s₂(n) = 0 for every n in zeroList
    sel_pos493F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck493F
open MonskyCheck MonskyFast

def zeroList : List Nat := [98401, 98403, 98409, 98411, 98417, 98418, 98419, 98426, 98435, 98443, 98458, 98459, 98465, 98466, 98467, 98483, 98491, 98506, 98507, 98513, 98521, 98522, 98529, 98537, 98538, 98554, 98555, 98562, 98563, 98570, 98593]
def posList : List (Nat × Nat) := [(98402, 2), (98405, 3), (98407, 1), (98410, 2), (98413, 1), (98414, 1), (98421, 1), (98422, 1), (98423, 1), (98427, 2), (98429, 1), (98430, 1), (98431, 1), (98434, 2), (98437, 1), (98438, 3), (98439, 3), (98445, 1), (98446, 1), (98447, 1), (98449, 2), (98453, 1), (98454, 1), (98455, 1), (98457, 2), (98461, 1), (98462, 1), (98463, 1), (98470, 1), (98471, 1), (98473, 2), (98474, 2), (98477, 3), (98479, 1), (98481, 2), (98482, 2), (98485, 1), (98486, 1), (98489, 2), (98493, 1), (98495, 1), (98497, 2), (98498, 2), (98499, 2), (98501, 1), (98502, 3), (98503, 3), (98509, 1), (98510, 1), (98511, 1), (98515, 2), (98517, 1), (98518, 1), (98519, 1), (98526, 1), (98530, 2), (98531, 2), (98533, 1), (98534, 3), (98535, 1), (98542, 1), (98543, 1), (98545, 2), (98546, 2), (98547, 2), (98551, 1), (98557, 1), (98558, 1), (98561, 2), (98565, 1), (98566, 3), (98567, 3), (98569, 2), (98571, 2), (98573, 1), (98574, 1), (98578, 2), (98579, 2), (98581, 1), (98582, 3), (98583, 1), (98585, 2), (98587, 2), (98589, 1), (98590, 1), (98591, 1), (98594, 2), (98597, 1), (98598, 1), (98599, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero493F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos493F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck493F

#print axioms MonskyCheck493F.sel_zero493F
#print axioms MonskyCheck493F.sel_pos493F
