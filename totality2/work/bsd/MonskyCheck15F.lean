/-
  bsd/MonskyCheck15F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 2801 ≤ n ≤ 3000, the lists of
  bsd/MonskyCheck15, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero15F   s₂(n) = 0 for every n in zeroList
    sel_pos15F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck15F
open MonskyCheck MonskyFast

def zeroList : List Nat := [2802, 2803, 2819, 2834, 2841, 2843, 2851, 2858, 2859, 2881, 2882, 2899, 2905, 2906, 2913, 2922, 2923, 2930, 2931, 2937, 2939, 2946, 2955, 2963, 2971, 2986, 2994]
def posList : List (Nat × Nat) := [(2801, 2), (2805, 1), (2806, 1), (2807, 3), (2810, 2), (2811, 2), (2813, 1), (2814, 1), (2815, 1), (2818, 2), (2821, 1), (2822, 3), (2823, 1), (2827, 2), (2829, 1), (2830, 1), (2831, 1), (2833, 2), (2837, 1), (2838, 3), (2839, 1), (2845, 3), (2846, 1), (2847, 1), (2849, 2), (2854, 1), (2855, 1), (2857, 2), (2861, 1), (2863, 1), (2865, 2), (2866, 2), (2867, 2), (2869, 1), (2870, 1), (2874, 2), (2877, 1), (2878, 1), (2879, 1), (2885, 1), (2886, 1), (2887, 1), (2893, 1), (2894, 1), (2895, 1), (2897, 2), (2901, 1), (2902, 1), (2903, 1), (2909, 1), (2910, 1), (2911, 1), (2914, 2), (2915, 2), (2917, 1), (2918, 1), (2919, 1), (2921, 2), (2926, 1), (2927, 1), (2929, 2), (2933, 1), (2935, 1), (2938, 2), (2941, 1), (2942, 1), (2945, 2), (2947, 2), (2949, 1), (2951, 1), (2953, 2), (2954, 2), (2957, 1), (2958, 1), (2959, 1), (2962, 2), (2965, 1), (2966, 1), (2967, 1), (2969, 2), (2973, 1), (2974, 1), (2977, 2), (2978, 2), (2981, 1), (2982, 1), (2983, 1), (2985, 2), (2987, 2), (2990, 1), (2991, 1), (2993, 4), (2995, 2), (2998, 1), (2999, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero15F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos15F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck15F

#print axioms MonskyCheck15F.sel_zero15F
#print axioms MonskyCheck15F.sel_pos15F
