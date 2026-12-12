/-
  bsd/MonskyCheck16F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 3001 ≤ n ≤ 3200, the lists of
  bsd/MonskyCheck16, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero16F   s₂(n) = 0 for every n in zeroList
    sel_pos16F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck16F
open MonskyCheck MonskyFast

def zeroList : List Nat := [3009, 3010, 3011, 3019, 3035, 3057, 3058, 3066, 3067, 3074, 3082, 3083, 3091, 3097, 3098, 3107, 3113, 3115, 3130, 3138, 3139, 3147, 3153, 3154, 3162, 3163, 3170, 3178, 3187, 3194]
def posList : List (Nat × Nat) := [(3001, 2), (3002, 2), (3003, 2), (3005, 3), (3007, 3), (3013, 1), (3014, 3), (3017, 2), (3018, 2), (3021, 1), (3022, 1), (3023, 1), (3026, 4), (3027, 2), (3029, 3), (3030, 1), (3031, 1), (3034, 2), (3037, 1), (3039, 1), (3041, 2), (3043, 2), (3045, 1), (3046, 1), (3047, 1), (3049, 2), (3053, 1), (3054, 1), (3055, 1), (3059, 2), (3061, 1), (3062, 1), (3063, 1), (3065, 2), (3070, 1), (3071, 1), (3073, 2), (3077, 1), (3079, 1), (3081, 2), (3085, 1), (3086, 1), (3089, 2), (3090, 2), (3093, 1), (3094, 1), (3095, 1), (3099, 2), (3101, 1), (3102, 1), (3103, 1), (3106, 2), (3109, 1), (3110, 1), (3111, 1), (3117, 1), (3118, 1), (3119, 1), (3121, 2), (3122, 2), (3126, 1), (3127, 1), (3129, 2), (3131, 2), (3133, 1), (3134, 1), (3135, 1), (3137, 2), (3142, 1), (3143, 3), (3145, 2), (3149, 1), (3151, 1), (3155, 2), (3157, 1), (3158, 1), (3161, 2), (3165, 1), (3166, 1), (3167, 1), (3169, 2), (3171, 2), (3173, 1), (3181, 1), (3182, 1), (3183, 1), (3189, 1), (3190, 1), (3191, 1), (3193, 2), (3197, 1), (3198, 1), (3199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero16F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos16F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck16F

#print axioms MonskyCheck16F.sel_zero16F
#print axioms MonskyCheck16F.sel_pos16F
