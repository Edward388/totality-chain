/-
  bsd/MonskyCheck251F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 50001 ≤ n ≤ 50200, the lists of
  bsd/MonskyCheck251, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero251F   s₂(n) = 0 for every n in zeroList
    sel_pos251F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck251F
open MonskyCheck MonskyFast

def zeroList : List Nat := [50009, 50010, 50017, 50019, 50026, 50035, 50041, 50042, 50051, 50065, 50073, 50074, 50082, 50083, 50097, 50098, 50106, 50107, 50115, 50123, 50131, 50138, 50145, 50147, 50155, 50163, 50170, 50171, 50178, 50186]
def posList : List (Nat × Nat) := [(50001, 2), (50002, 2), (50003, 2), (50005, 1), (50006, 1), (50007, 1), (50011, 2), (50014, 3), (50015, 1), (50018, 2), (50021, 1), (50023, 1), (50027, 2), (50030, 1), (50033, 2), (50034, 2), (50037, 1), (50038, 1), (50039, 1), (50043, 2), (50045, 3), (50046, 1), (50047, 1), (50053, 1), (50054, 1), (50055, 1), (50057, 2), (50059, 2), (50061, 3), (50062, 1), (50063, 1), (50066, 2), (50069, 1), (50070, 1), (50071, 1), (50077, 1), (50079, 1), (50081, 2), (50086, 1), (50087, 1), (50089, 2), (50090, 2), (50091, 2), (50093, 1), (50095, 1), (50099, 2), (50101, 1), (50102, 1), (50105, 2), (50109, 1), (50110, 1), (50111, 1), (50113, 2), (50114, 2), (50117, 1), (50118, 3), (50119, 1), (50122, 2), (50126, 1), (50129, 2), (50133, 1), (50134, 1), (50135, 3), (50137, 2), (50141, 1), (50142, 1), (50143, 1), (50146, 2), (50149, 3), (50151, 1), (50153, 2), (50154, 2), (50158, 1), (50159, 1), (50161, 2), (50162, 2), (50165, 1), (50167, 1), (50169, 2), (50173, 1), (50174, 1), (50177, 2), (50181, 1), (50182, 3), (50183, 1), (50185, 2), (50187, 2), (50189, 1), (50190, 1), (50191, 1), (50194, 2), (50195, 2), (50197, 1), (50198, 1), (50199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero251F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos251F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck251F

#print axioms MonskyCheck251F.sel_zero251F
#print axioms MonskyCheck251F.sel_pos251F
