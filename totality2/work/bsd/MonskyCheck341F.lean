/-
  bsd/MonskyCheck341F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 68001 ≤ n ≤ 68200, the lists of
  bsd/MonskyCheck341, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero341F   s₂(n) = 0 for every n in zeroList
    sel_pos341F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck341F
open MonskyCheck MonskyFast

def zeroList : List Nat := [68003, 68010, 68027, 68059, 68073, 68074, 68082, 68083, 68090, 68091, 68097, 68099, 68115, 68122, 68131, 68145, 68146, 68147, 68153, 68154, 68155, 68162, 68163, 68170, 68171, 68178, 68179, 68186, 68187, 68195]
def posList : List (Nat × Nat) := [(68001, 2), (68005, 1), (68006, 1), (68007, 1), (68009, 2), (68011, 2), (68014, 1), (68015, 1), (68017, 2), (68018, 2), (68019, 2), (68021, 1), (68023, 1), (68026, 2), (68029, 1), (68030, 1), (68033, 2), (68034, 2), (68035, 2), (68037, 1), (68038, 1), (68039, 1), (68041, 2), (68042, 2), (68043, 2), (68045, 3), (68046, 1), (68047, 1), (68051, 2), (68053, 1), (68054, 1), (68055, 1), (68057, 2), (68062, 1), (68063, 1), (68065, 2), (68066, 2), (68069, 1), (68070, 1), (68071, 1), (68077, 1), (68078, 1), (68079, 1), (68081, 2), (68086, 3), (68087, 1), (68089, 2), (68093, 1), (68095, 1), (68098, 2), (68101, 1), (68102, 1), (68105, 2), (68106, 2), (68109, 3), (68111, 1), (68113, 2), (68114, 2), (68117, 3), (68118, 3), (68119, 1), (68126, 3), (68127, 1), (68129, 2), (68133, 1), (68134, 1), (68135, 1), (68137, 2), (68138, 2), (68141, 1), (68142, 1), (68143, 1), (68149, 1), (68151, 1), (68158, 1), (68161, 2), (68165, 1), (68167, 1), (68169, 2), (68173, 1), (68174, 1), (68177, 2), (68181, 1), (68182, 1), (68183, 3), (68185, 4), (68189, 1), (68190, 1), (68191, 1), (68194, 2), (68197, 1), (68198, 1), (68199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero341F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos341F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck341F

#print axioms MonskyCheck341F.sel_zero341F
#print axioms MonskyCheck341F.sel_pos341F
