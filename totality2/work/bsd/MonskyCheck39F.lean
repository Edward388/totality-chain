/-
  bsd/MonskyCheck39F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 7601 ≤ n ≤ 7800, the lists of
  bsd/MonskyCheck39, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero39F   s₂(n) = 0 for every n in zeroList
    sel_pos39F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck39F
open MonskyCheck MonskyFast

def zeroList : List Nat := [7601, 7603, 7617, 7618, 7619, 7626, 7627, 7634, 7635, 7642, 7643, 7657, 7665, 7667, 7674, 7683, 7691, 7697, 7698, 7699, 7705, 7706, 7714, 7715, 7723, 7729, 7730, 7737, 7738, 7746, 7754, 7755, 7763, 7770, 7771, 7777]
def posList : List (Nat × Nat) := [(7602, 2), (7606, 1), (7607, 1), (7609, 2), (7610, 2), (7611, 2), (7613, 1), (7615, 1), (7621, 1), (7622, 1), (7629, 1), (7630, 1), (7631, 1), (7633, 2), (7637, 1), (7638, 1), (7639, 1), (7645, 1), (7646, 1), (7647, 1), (7649, 2), (7651, 2), (7653, 1), (7654, 1), (7655, 1), (7658, 2), (7661, 1), (7662, 1), (7663, 3), (7666, 2), (7669, 1), (7670, 1), (7671, 1), (7673, 2), (7678, 1), (7679, 1), (7681, 2), (7682, 2), (7685, 3), (7687, 1), (7689, 2), (7690, 2), (7694, 1), (7701, 1), (7702, 1), (7703, 1), (7707, 2), (7709, 1), (7710, 1), (7711, 1), (7717, 1), (7718, 1), (7719, 1), (7721, 2), (7726, 1), (7727, 1), (7733, 1), (7734, 1), (7735, 1), (7739, 2), (7741, 1), (7743, 1), (7745, 2), (7747, 2), (7751, 1), (7753, 2), (7757, 1), (7759, 1), (7761, 2), (7762, 2), (7765, 1), (7766, 3), (7769, 4), (7773, 1), (7778, 2), (7779, 2), (7781, 1), (7782, 3), (7783, 1), (7786, 2), (7787, 2), (7789, 1), (7790, 1), (7793, 2), (7795, 2), (7797, 1), (7798, 1), (7799, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero39F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos39F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck39F

#print axioms MonskyCheck39F.sel_zero39F
#print axioms MonskyCheck39F.sel_pos39F
