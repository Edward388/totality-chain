/-
  bsd/MonskyCheck17F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 3201 ≤ n ≤ 3400, the lists of
  bsd/MonskyCheck17, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero17F   s₂(n) = 0 for every n in zeroList
    sel_pos17F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck17F
open MonskyCheck MonskyFast

def zeroList : List Nat := [3203, 3210, 3219, 3226, 3227, 3235, 3242, 3251, 3259, 3273, 3274, 3282, 3291, 3297, 3299, 3306, 3307, 3315, 3323, 3331, 3338, 3345, 3347, 3354, 3363, 3369, 3370, 3371, 3377, 3378, 3386, 3395]
def posList : List (Nat × Nat) := [(3201, 2), (3202, 2), (3205, 3), (3206, 1), (3207, 1), (3209, 2), (3214, 1), (3215, 1), (3217, 2), (3218, 2), (3221, 1), (3223, 1), (3229, 1), (3230, 1), (3233, 2), (3237, 1), (3238, 1), (3239, 1), (3241, 2), (3243, 2), (3245, 1), (3246, 1), (3247, 3), (3253, 1), (3254, 1), (3255, 1), (3257, 2), (3261, 1), (3262, 3), (3263, 1), (3265, 2), (3266, 2), (3269, 1), (3270, 1), (3271, 1), (3277, 1), (3278, 1), (3279, 1), (3281, 2), (3286, 1), (3287, 1), (3289, 2), (3290, 2), (3293, 1), (3295, 1), (3298, 2), (3301, 1), (3302, 1), (3305, 2), (3309, 1), (3310, 1), (3311, 1), (3313, 2), (3314, 2), (3317, 1), (3318, 1), (3319, 1), (3322, 2), (3326, 1), (3327, 1), (3329, 2), (3333, 1), (3334, 1), (3335, 1), (3337, 2), (3341, 3), (3342, 1), (3343, 1), (3346, 2), (3349, 1), (3351, 1), (3353, 2), (3355, 2), (3358, 3), (3359, 1), (3361, 2), (3365, 1), (3367, 1), (3373, 1), (3374, 1), (3379, 2), (3382, 1), (3383, 1), (3385, 2), (3387, 2), (3389, 1), (3390, 1), (3391, 1), (3394, 2), (3397, 1), (3398, 1), (3399, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero17F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos17F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck17F

#print axioms MonskyCheck17F.sel_zero17F
#print axioms MonskyCheck17F.sel_pos17F
