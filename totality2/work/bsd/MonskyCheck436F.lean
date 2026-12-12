/-
  bsd/MonskyCheck436F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 87001 ≤ n ≤ 87200, the lists of
  bsd/MonskyCheck436, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero436F   s₂(n) = 0 for every n in zeroList
    sel_pos436F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck436F
open MonskyCheck MonskyFast

def zeroList : List Nat := [87009, 87010, 87011, 87018, 87026, 87027, 87033, 87034, 87043, 87058, 87059, 87065, 87067, 87074, 87081, 87082, 87083, 87090, 87091, 87097, 87098, 87099, 87105, 87107, 87115, 87123, 87130, 87139, 87146, 87153, 87161, 87162, 87163, 87177, 87179, 87187, 87194, 87195]
def posList : List (Nat × Nat) := [(87002, 2), (87005, 3), (87006, 1), (87007, 1), (87013, 1), (87014, 3), (87015, 1), (87017, 2), (87019, 2), (87022, 1), (87023, 3), (87029, 1), (87031, 3), (87037, 1), (87038, 3), (87041, 2), (87042, 2), (87045, 1), (87046, 1), (87047, 1), (87049, 2), (87051, 2), (87053, 1), (87054, 1), (87055, 1), (87061, 3), (87062, 1), (87063, 1), (87069, 1), (87070, 1), (87071, 1), (87077, 1), (87078, 1), (87085, 1), (87086, 1), (87087, 1), (87089, 4), (87094, 1), (87095, 1), (87101, 3), (87103, 1), (87106, 4), (87109, 1), (87110, 3), (87113, 2), (87114, 2), (87117, 3), (87118, 1), (87119, 1), (87121, 2), (87126, 1), (87127, 3), (87133, 1), (87134, 1), (87135, 1), (87137, 2), (87141, 3), (87142, 1), (87143, 1), (87145, 2), (87149, 1), (87151, 1), (87154, 2), (87155, 2), (87157, 1), (87158, 1), (87159, 1), (87166, 1), (87167, 1), (87169, 2), (87170, 2), (87173, 1), (87178, 2), (87181, 1), (87182, 1), (87185, 2), (87186, 2), (87189, 1), (87190, 1), (87191, 1), (87193, 2), (87197, 1), (87198, 1), (87199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero436F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos436F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck436F

#print axioms MonskyCheck436F.sel_zero436F
#print axioms MonskyCheck436F.sel_pos436F
