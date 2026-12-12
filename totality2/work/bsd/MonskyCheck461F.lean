/-
  bsd/MonskyCheck461F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 92001 ≤ n ≤ 92200, the lists of
  bsd/MonskyCheck461, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero461F   s₂(n) = 0 for every n in zeroList
    sel_pos461F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck461F
open MonskyCheck MonskyFast

def zeroList : List Nat := [92002, 92003, 92010, 92011, 92018, 92027, 92035, 92042, 92051, 92066, 92067, 92082, 92083, 92107, 92114, 92121, 92122, 92130, 92131, 92139, 92145, 92147, 92155, 92162, 92179, 92185, 92186]
def posList : List (Nat × Nat) := [(92001, 2), (92005, 3), (92006, 1), (92009, 2), (92013, 1), (92014, 1), (92015, 1), (92017, 2), (92019, 2), (92021, 1), (92023, 1), (92026, 2), (92029, 1), (92030, 1), (92031, 1), (92033, 2), (92037, 1), (92038, 3), (92039, 1), (92041, 2), (92045, 5), (92047, 1), (92049, 2), (92053, 1), (92054, 1), (92057, 2), (92058, 2), (92059, 2), (92062, 3), (92063, 1), (92065, 2), (92069, 1), (92073, 2), (92074, 2), (92077, 1), (92078, 3), (92085, 1), (92086, 3), (92087, 3), (92089, 2), (92090, 2), (92091, 2), (92093, 1), (92094, 1), (92095, 1), (92098, 2), (92099, 2), (92101, 1), (92102, 1), (92103, 1), (92109, 1), (92110, 1), (92111, 1), (92113, 2), (92117, 1), (92118, 1), (92119, 1), (92123, 2), (92126, 1), (92127, 1), (92129, 2), (92134, 1), (92135, 1), (92137, 2), (92138, 2), (92141, 1), (92143, 1), (92146, 2), (92149, 1), (92153, 2), (92154, 2), (92157, 3), (92158, 1), (92159, 1), (92161, 2), (92163, 2), (92165, 1), (92166, 3), (92167, 3), (92170, 2), (92171, 2), (92173, 1), (92174, 3), (92177, 2), (92181, 1), (92182, 1), (92183, 1), (92189, 1), (92190, 1), (92193, 2), (92194, 2), (92195, 2), (92197, 1), (92198, 1), (92199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero461F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos461F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck461F

#print axioms MonskyCheck461F.sel_zero461F
#print axioms MonskyCheck461F.sel_pos461F
