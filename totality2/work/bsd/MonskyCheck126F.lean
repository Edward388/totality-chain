/-
  bsd/MonskyCheck126F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 25001 ≤ n ≤ 25200, the lists of
  bsd/MonskyCheck126, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero126F   s₂(n) = 0 for every n in zeroList
    sel_pos126F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck126F
open MonskyCheck MonskyFast

def zeroList : List Nat := [25003, 25017, 25034, 25041, 25042, 25051, 25058, 25066, 25082, 25089, 25099, 25107, 25114, 25115, 25123, 25130, 25145, 25147, 25161, 25163, 25171, 25178, 25179, 25185, 25193]
def posList : List (Nat × Nat) := [(25001, 2), (25005, 1), (25006, 1), (25007, 3), (25009, 2), (25010, 2), (25013, 1), (25014, 1), (25015, 1), (25018, 2), (25019, 2), (25021, 1), (25022, 1), (25023, 1), (25026, 2), (25027, 2), (25030, 1), (25031, 1), (25033, 2), (25035, 2), (25037, 1), (25043, 2), (25045, 3), (25046, 1), (25049, 2), (25053, 1), (25054, 1), (25055, 1), (25057, 2), (25059, 2), (25061, 1), (25062, 3), (25063, 1), (25067, 2), (25069, 1), (25070, 1), (25071, 1), (25073, 2), (25077, 1), (25078, 1), (25079, 1), (25081, 2), (25085, 3), (25086, 1), (25087, 1), (25090, 2), (25091, 2), (25093, 1), (25094, 1), (25095, 1), (25097, 2), (25098, 2), (25102, 1), (25103, 1), (25105, 2), (25106, 2), (25109, 1), (25111, 1), (25113, 2), (25117, 1), (25118, 1), (25121, 2), (25122, 2), (25126, 3), (25127, 1), (25129, 2), (25131, 2), (25133, 3), (25134, 1), (25135, 1), (25138, 2), (25139, 2), (25141, 1), (25142, 1), (25149, 1), (25151, 3), (25153, 2), (25154, 2), (25157, 1), (25158, 1), (25159, 1), (25162, 2), (25165, 1), (25166, 1), (25167, 1), (25169, 2), (25170, 2), (25174, 3), (25177, 4), (25183, 1), (25187, 2), (25189, 1), (25190, 1), (25194, 2), (25195, 2), (25197, 1), (25198, 1), (25199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero126F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos126F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck126F

#print axioms MonskyCheck126F.sel_zero126F
#print axioms MonskyCheck126F.sel_pos126F
