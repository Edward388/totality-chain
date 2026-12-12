/-
  bsd/MonskyCheck4.lean — T39 cycle 154: Monsky's 2-Selmer matrix for squarefree 601 ≤ n ≤ 800, by rfl.
  s₂(n) = 0 for 38 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 85 values
  as listed. Agreement with the computed ranks (rank ≤ s₂, rank ≡ s₂ mod 2): BSD_LOG cycle 154.
-/
import bsd.MonskyCheck

namespace MonskyCheck4
open MonskyCheck

def zeroList : List Nat := [610, 611, 618, 619, 633, 634, 635, 642, 643, 649, 659, 665, 681, 682, 683, 690, 691, 698, 699, 705, 707, 714, 715, 730, 737, 739, 746, 753, 754, 762, 770, 771, 778, 779, 786, 787, 794, 795]
def posList : List (Nat × Nat) := [(601, 2), (602, 2), (606, 1), (607, 1), (609, 2), (613, 1), (614, 1), (615, 1), (617, 2), (622, 1), (623, 1), (626, 2), (627, 2), (629, 1), (631, 1), (638, 1), (641, 2), (645, 1), (646, 3), (647, 1), (651, 2), (653, 1), (654, 1), (655, 1), (658, 2), (661, 1), (662, 1), (663, 1), (667, 2), (669, 1), (670, 1), (671, 1), (673, 2), (674, 2), (677, 1), (678, 1), (679, 1), (685, 1), (687, 1), (689, 2), (694, 1), (695, 1), (697, 2), (701, 1), (703, 1), (706, 2), (709, 1), (710, 1), (713, 2), (717, 1), (718, 1), (719, 1), (721, 2), (723, 2), (727, 1), (731, 2), (733, 1), (734, 1), (741, 1), (742, 1), (743, 1), (745, 2), (749, 1), (751, 1), (755, 2), (757, 1), (758, 1), (759, 1), (761, 2), (763, 2), (766, 1), (767, 1), (769, 2), (773, 1), (777, 2), (781, 1), (782, 1), (785, 2), (789, 1), (790, 1), (791, 3), (793, 2), (797, 1), (798, 1), (799, 3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero4 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos4 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck4

#print axioms MonskyCheck4.sel_zero4
#print axioms MonskyCheck4.sel_pos4
