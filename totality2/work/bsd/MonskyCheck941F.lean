/-
  bsd/MonskyCheck941F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 188001 ≤ n ≤ 188200, the lists of
  bsd/MonskyCheck941, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero941F   s₂(n) = 0 for every n in zeroList
    sel_pos941F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck941F
open MonskyCheck MonskyFast

def zeroList : List Nat := [188011, 188026, 188033, 188035, 188043, 188049, 188058, 188059, 188067, 188074, 188083, 188089, 188107, 188121, 188122, 188129, 188130, 188131, 188138, 188147, 188161, 188162, 188169, 188171, 188177, 188178, 188179, 188186, 188193, 188195]
def posList : List (Nat × Nat) := [(188002, 2), (188003, 2), (188005, 1), (188006, 1), (188007, 1), (188009, 2), (188014, 1), (188015, 3), (188017, 2), (188018, 2), (188021, 1), (188022, 1), (188023, 1), (188027, 2), (188029, 1), (188030, 1), (188031, 1), (188038, 1), (188039, 1), (188041, 2), (188042, 2), (188045, 1), (188047, 3), (188051, 2), (188053, 1), (188054, 1), (188057, 2), (188061, 1), (188063, 1), (188065, 2), (188066, 2), (188069, 1), (188070, 1), (188071, 1), (188077, 1), (188078, 1), (188079, 1), (188085, 1), (188086, 1), (188087, 3), (188090, 2), (188093, 1), (188094, 1), (188095, 1), (188098, 2), (188099, 2), (188101, 1), (188102, 3), (188103, 1), (188105, 2), (188106, 2), (188110, 1), (188113, 4), (188114, 2), (188115, 2), (188117, 1), (188119, 1), (188123, 2), (188126, 1), (188133, 1), (188134, 1), (188135, 3), (188137, 2), (188141, 1), (188142, 1), (188143, 1), (188146, 2), (188149, 1), (188151, 1), (188153, 2), (188157, 1), (188158, 1), (188159, 1), (188165, 1), (188166, 3), (188167, 3), (188170, 2), (188173, 3), (188174, 3), (188182, 1), (188183, 1), (188185, 2), (188187, 2), (188189, 1), (188191, 1), (188194, 4), (188197, 1), (188198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero941F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos941F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck941F

#print axioms MonskyCheck941F.sel_zero941F
#print axioms MonskyCheck941F.sel_pos941F
