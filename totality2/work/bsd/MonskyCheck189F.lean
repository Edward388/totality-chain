/-
  bsd/MonskyCheck189F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 37601 ≤ n ≤ 37800, the lists of
  bsd/MonskyCheck189, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero189F   s₂(n) = 0 for every n in zeroList
    sel_pos189F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck189F
open MonskyCheck MonskyFast

def zeroList : List Nat := [37601, 37617, 37619, 37626, 37635, 37641, 37642, 37643, 37666, 37667, 37682, 37689, 37691, 37697, 37698, 37699, 37707, 37713, 37714, 37721, 37723, 37738, 37747, 37753, 37754, 37761, 37769, 37771, 37778, 37787, 37794]
def posList : List (Nat × Nat) := [(37603, 2), (37605, 1), (37606, 1), (37607, 1), (37609, 2), (37610, 2), (37613, 1), (37614, 1), (37615, 1), (37618, 2), (37621, 1), (37622, 1), (37623, 1), (37627, 2), (37630, 1), (37633, 2), (37634, 2), (37637, 1), (37639, 1), (37645, 3), (37646, 3), (37649, 2), (37651, 2), (37653, 1), (37654, 1), (37655, 1), (37657, 2), (37658, 2), (37659, 2), (37661, 1), (37662, 1), (37663, 1), (37669, 1), (37670, 1), (37671, 1), (37673, 2), (37677, 1), (37678, 1), (37679, 1), (37685, 1), (37686, 3), (37690, 2), (37693, 1), (37694, 3), (37695, 1), (37702, 1), (37703, 1), (37705, 2), (37706, 2), (37709, 1), (37711, 1), (37715, 2), (37717, 1), (37718, 1), (37722, 2), (37726, 1), (37727, 3), (37729, 2), (37731, 2), (37733, 3), (37734, 1), (37735, 1), (37739, 2), (37741, 1), (37742, 1), (37743, 1), (37745, 2), (37749, 1), (37751, 1), (37757, 1), (37758, 1), (37759, 1), (37762, 2), (37763, 2), (37765, 1), (37766, 1), (37767, 1), (37770, 2), (37774, 1), (37777, 2), (37781, 1), (37783, 1), (37785, 2), (37786, 2), (37789, 1), (37790, 1), (37793, 2), (37795, 2), (37797, 1), (37798, 1), (37799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero189F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos189F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck189F

#print axioms MonskyCheck189F.sel_zero189F
#print axioms MonskyCheck189F.sel_pos189F
