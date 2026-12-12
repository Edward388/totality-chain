/-
  bsd/MonskyCheck206F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 41001 ≤ n ≤ 41200, the lists of
  bsd/MonskyCheck206, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero206F   s₂(n) = 0 for every n in zeroList
    sel_pos206F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck206F
open MonskyCheck MonskyFast

def zeroList : List Nat := [41001, 41002, 41003, 41010, 41011, 41018, 41034, 41051, 41059, 41066, 41073, 41074, 41082, 41083, 41091, 41098, 41099, 41106, 41114, 41115, 41122, 41129, 41131, 41138, 41145, 41146, 41162, 41163, 41169, 41170, 41171, 41179, 41194, 41195]
def posList : List (Nat × Nat) := [(41005, 1), (41006, 1), (41007, 1), (41009, 2), (41014, 1), (41015, 1), (41017, 2), (41021, 3), (41023, 1), (41026, 2), (41027, 2), (41029, 3), (41030, 1), (41033, 2), (41035, 2), (41037, 1), (41039, 1), (41041, 2), (41042, 2), (41043, 2), (41045, 3), (41046, 3), (41047, 1), (41053, 1), (41054, 1), (41055, 1), (41057, 2), (41061, 1), (41063, 1), (41065, 2), (41069, 1), (41071, 1), (41077, 1), (41078, 1), (41079, 1), (41081, 2), (41086, 1), (41087, 1), (41089, 2), (41090, 2), (41093, 3), (41095, 1), (41097, 2), (41101, 1), (41102, 1), (41105, 2), (41107, 2), (41109, 1), (41110, 1), (41113, 2), (41117, 1), (41118, 1), (41119, 1), (41123, 2), (41126, 1), (41127, 1), (41133, 1), (41134, 1), (41135, 1), (41137, 2), (41141, 1), (41142, 1), (41143, 1), (41147, 2), (41149, 1), (41151, 3), (41153, 2), (41155, 2), (41158, 1), (41159, 1), (41161, 2), (41165, 1), (41167, 3), (41173, 1), (41174, 1), (41177, 2), (41178, 2), (41181, 3), (41182, 1), (41183, 1), (41185, 2), (41186, 2), (41187, 2), (41189, 1), (41190, 1), (41191, 3), (41197, 3), (41198, 1), (41199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero206F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos206F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck206F

#print axioms MonskyCheck206F.sel_zero206F
#print axioms MonskyCheck206F.sel_pos206F
