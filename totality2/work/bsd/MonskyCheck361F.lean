/-
  bsd/MonskyCheck361F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 72001 ≤ n ≤ 72200, the lists of
  bsd/MonskyCheck361, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero361F   s₂(n) = 0 for every n in zeroList
    sel_pos361F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck361F
open MonskyCheck MonskyFast

def zeroList : List Nat := [72002, 72010, 72011, 72017, 72019, 72026, 72035, 72042, 72043, 72051, 72057, 72059, 72066, 72067, 72074, 72083, 72091, 72098, 72105, 72114, 72115, 72122, 72123, 72129, 72130, 72131, 72137, 72138, 72139, 72145, 72170, 72193, 72195]
def posList : List (Nat × Nat) := [(72001, 4), (72003, 2), (72005, 3), (72006, 1), (72007, 1), (72013, 3), (72014, 1), (72015, 3), (72021, 1), (72022, 1), (72023, 1), (72029, 3), (72031, 1), (72033, 2), (72034, 2), (72037, 1), (72038, 1), (72039, 1), (72041, 2), (72046, 1), (72047, 1), (72049, 2), (72053, 1), (72055, 1), (72058, 2), (72061, 1), (72062, 3), (72065, 2), (72069, 1), (72070, 1), (72071, 3), (72073, 2), (72077, 1), (72078, 1), (72082, 2), (72085, 3), (72086, 1), (72087, 1), (72089, 2), (72093, 1), (72094, 1), (72095, 1), (72097, 4), (72101, 1), (72102, 1), (72103, 1), (72106, 2), (72107, 2), (72109, 1), (72110, 1), (72113, 2), (72118, 3), (72119, 3), (72121, 2), (72127, 1), (72133, 3), (72134, 1), (72141, 1), (72142, 3), (72143, 1), (72146, 2), (72147, 2), (72149, 1), (72151, 3), (72154, 2), (72155, 2), (72157, 1), (72158, 1), (72159, 1), (72161, 2), (72165, 1), (72166, 1), (72167, 1), (72169, 2), (72173, 1), (72174, 1), (72178, 2), (72179, 2), (72181, 1), (72182, 1), (72183, 1), (72185, 2), (72186, 2), (72187, 2), (72190, 1), (72191, 3), (72194, 2), (72197, 1), (72199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero361F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos361F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck361F

#print axioms MonskyCheck361F.sel_zero361F
#print axioms MonskyCheck361F.sel_pos361F
