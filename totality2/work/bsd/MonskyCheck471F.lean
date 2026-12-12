/-
  bsd/MonskyCheck471F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 94001 ≤ n ≤ 94200, the lists of
  bsd/MonskyCheck471, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero471F   s₂(n) = 0 for every n in zeroList
    sel_pos471F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck471F
open MonskyCheck MonskyFast

def zeroList : List Nat := [94001, 94002, 94003, 94010, 94011, 94018, 94027, 94035, 94043, 94074, 94098, 94099, 94123, 94130, 94137, 94139, 94146, 94147, 94155, 94161, 94163, 94186, 94193]
def posList : List (Nat × Nat) := [(94006, 3), (94007, 1), (94009, 2), (94013, 1), (94015, 1), (94019, 2), (94021, 1), (94022, 1), (94026, 2), (94029, 1), (94030, 1), (94033, 2), (94034, 2), (94037, 1), (94038, 1), (94039, 1), (94042, 2), (94045, 1), (94046, 1), (94047, 1), (94049, 2), (94051, 2), (94053, 1), (94054, 3), (94055, 1), (94057, 2), (94058, 2), (94061, 1), (94062, 1), (94063, 1), (94065, 2), (94066, 2), (94067, 2), (94069, 1), (94070, 3), (94071, 1), (94073, 2), (94078, 3), (94079, 1), (94081, 2), (94082, 2), (94083, 2), (94085, 1), (94087, 3), (94089, 2), (94091, 2), (94093, 1), (94094, 1), (94097, 4), (94101, 1), (94102, 1), (94103, 1), (94105, 2), (94106, 2), (94107, 2), (94109, 1), (94110, 1), (94111, 1), (94114, 2), (94115, 2), (94117, 1), (94118, 1), (94119, 1), (94121, 2), (94126, 1), (94127, 1), (94134, 1), (94135, 1), (94141, 1), (94142, 1), (94143, 1), (94145, 2), (94151, 1), (94153, 2), (94154, 2), (94157, 1), (94159, 1), (94165, 3), (94166, 1), (94169, 2), (94170, 2), (94171, 2), (94173, 1), (94174, 1), (94177, 4), (94179, 2), (94181, 3), (94182, 1), (94183, 1), (94187, 2), (94189, 1), (94190, 1), (94191, 1), (94195, 2), (94197, 1), (94198, 1), (94199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero471F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos471F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck471F

#print axioms MonskyCheck471F.sel_zero471F
#print axioms MonskyCheck471F.sel_pos471F
