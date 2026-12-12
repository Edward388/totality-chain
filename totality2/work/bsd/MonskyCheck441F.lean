/-
  bsd/MonskyCheck441F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 88001 ≤ n ≤ 88200, the lists of
  bsd/MonskyCheck441, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero441F   s₂(n) = 0 for every n in zeroList
    sel_pos441F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck441F
open MonskyCheck MonskyFast

def zeroList : List Nat := [88003, 88017, 88019, 88027, 88033, 88041, 88042, 88043, 88058, 88059, 88066, 88089, 88091, 88098, 88105, 88106, 88114, 88115, 88121, 88122, 88123, 88131, 88138, 88139, 88154, 88161, 88163, 88171, 88179, 88186, 88193, 88194]
def posList : List (Nat × Nat) := [(88001, 2), (88005, 1), (88006, 1), (88007, 1), (88009, 2), (88010, 2), (88013, 1), (88014, 1), (88015, 1), (88018, 2), (88021, 1), (88022, 1), (88023, 1), (88026, 2), (88030, 1), (88031, 1), (88034, 2), (88035, 2), (88037, 1), (88039, 1), (88045, 3), (88046, 1), (88051, 2), (88054, 1), (88055, 1), (88057, 2), (88061, 1), (88062, 1), (88063, 1), (88067, 2), (88069, 1), (88070, 1), (88071, 1), (88073, 2), (88077, 3), (88078, 1), (88079, 1), (88081, 2), (88082, 2), (88085, 1), (88086, 1), (88087, 1), (88090, 2), (88093, 1), (88094, 1), (88095, 1), (88097, 2), (88099, 2), (88103, 1), (88107, 2), (88109, 1), (88111, 1), (88113, 2), (88117, 1), (88118, 1), (88126, 1), (88127, 1), (88129, 2), (88130, 2), (88133, 1), (88134, 1), (88135, 1), (88141, 1), (88142, 1), (88143, 1), (88147, 2), (88149, 1), (88153, 2), (88157, 1), (88158, 1), (88159, 1), (88162, 4), (88165, 1), (88166, 1), (88167, 1), (88169, 2), (88170, 2), (88174, 1), (88177, 2), (88178, 2), (88181, 3), (88183, 1), (88185, 2), (88187, 2), (88189, 3), (88190, 1), (88195, 2), (88197, 1), (88198, 1), (88199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero441F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos441F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck441F

#print axioms MonskyCheck441F.sel_zero441F
#print axioms MonskyCheck441F.sel_pos441F
