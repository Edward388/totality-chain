/-
  bsd/MonskyCheck14.lean — T39 cycle 333 (goal G68): Monsky's 2-Selmer matrix for squarefree 2601 ≤ n ≤ 2800, by rfl.
  s₂(n) = 0 for 31 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 89 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck14
open MonskyCheck

def zeroList : List Nat := [2602, 2618, 2626, 2634, 2635, 2641, 2643, 2649, 2651, 2658, 2659, 2666, 2683, 2690, 2697, 2699, 2707, 2721, 2731, 2739, 2746, 2747, 2761, 2762, 2769, 2770, 2771, 2778, 2779, 2787, 2795]
def posList : List (Nat × Nat) := [(2603, 2), (2605, 3), (2606, 1), (2607, 1), (2609, 2), (2611, 2), (2613, 1), (2614, 1), (2615, 1), (2617, 2), (2621, 1), (2622, 1), (2623, 1), (2627, 2), (2629, 1), (2630, 1), (2631, 1), (2633, 2), (2638, 1), (2639, 1), (2642, 2), (2647, 1), (2653, 1), (2654, 1), (2657, 2), (2661, 1), (2663, 1), (2665, 2), (2667, 2), (2669, 3), (2670, 1), (2671, 1), (2674, 2), (2677, 1), (2678, 1), (2679, 1), (2681, 2), (2685, 1), (2686, 1), (2687, 1), (2689, 2), (2693, 1), (2694, 1), (2698, 2), (2701, 3), (2702, 3), (2703, 1), (2705, 2), (2706, 2), (2710, 1), (2711, 1), (2713, 2), (2714, 2), (2715, 2), (2717, 1), (2719, 1), (2722, 2), (2723, 2), (2726, 1), (2729, 2), (2730, 2), (2733, 1), (2734, 1), (2735, 1), (2737, 2), (2741, 1), (2742, 3), (2743, 1), (2749, 1), (2751, 1), (2753, 2), (2755, 2), (2757, 1), (2758, 1), (2759, 1), (2765, 1), (2766, 1), (2767, 1), (2773, 1), (2774, 3), (2777, 2), (2782, 1), (2785, 2), (2786, 2), (2789, 1), (2791, 1), (2794, 2), (2797, 1), (2798, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero14 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos14 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck14

#print axioms MonskyCheck14.sel_zero14
#print axioms MonskyCheck14.sel_pos14
