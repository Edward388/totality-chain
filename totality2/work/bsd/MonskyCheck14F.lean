/-
  bsd/MonskyCheck14F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 2601 ≤ n ≤ 2800, the lists of
  bsd/MonskyCheck14, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero14F   s₂(n) = 0 for every n in zeroList
    sel_pos14F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck14F
open MonskyCheck MonskyFast

def zeroList : List Nat := [2602, 2618, 2626, 2634, 2635, 2641, 2643, 2649, 2651, 2658, 2659, 2666, 2683, 2690, 2697, 2699, 2707, 2721, 2731, 2739, 2746, 2747, 2761, 2762, 2769, 2770, 2771, 2778, 2779, 2787, 2795]
def posList : List (Nat × Nat) := [(2603, 2), (2605, 3), (2606, 1), (2607, 1), (2609, 2), (2611, 2), (2613, 1), (2614, 1), (2615, 1), (2617, 2), (2621, 1), (2622, 1), (2623, 1), (2627, 2), (2629, 1), (2630, 1), (2631, 1), (2633, 2), (2638, 1), (2639, 1), (2642, 2), (2647, 1), (2653, 1), (2654, 1), (2657, 2), (2661, 1), (2663, 1), (2665, 2), (2667, 2), (2669, 3), (2670, 1), (2671, 1), (2674, 2), (2677, 1), (2678, 1), (2679, 1), (2681, 2), (2685, 1), (2686, 1), (2687, 1), (2689, 2), (2693, 1), (2694, 1), (2698, 2), (2701, 3), (2702, 3), (2703, 1), (2705, 2), (2706, 2), (2710, 1), (2711, 1), (2713, 2), (2714, 2), (2715, 2), (2717, 1), (2719, 1), (2722, 2), (2723, 2), (2726, 1), (2729, 2), (2730, 2), (2733, 1), (2734, 1), (2735, 1), (2737, 2), (2741, 1), (2742, 3), (2743, 1), (2749, 1), (2751, 1), (2753, 2), (2755, 2), (2757, 1), (2758, 1), (2759, 1), (2765, 1), (2766, 1), (2767, 1), (2773, 1), (2774, 3), (2777, 2), (2782, 1), (2785, 2), (2786, 2), (2789, 1), (2791, 1), (2794, 2), (2797, 1), (2798, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero14F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos14F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck14F

#print axioms MonskyCheck14F.sel_zero14F
#print axioms MonskyCheck14F.sel_pos14F
