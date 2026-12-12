/-
  bsd/MonskyCheck76F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 15001 ≤ n ≤ 15200, the lists of
  bsd/MonskyCheck76, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero76F   s₂(n) = 0 for every n in zeroList
    sel_pos76F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck76F
open MonskyCheck MonskyFast

def zeroList : List Nat := [15002, 15009, 15018, 15026, 15027, 15033, 15034, 15042, 15051, 15065, 15081, 15082, 15083, 15090, 15091, 15098, 15107, 15114, 15115, 15131, 15139, 15146, 15153, 15155, 15177, 15178, 15186, 15187, 15195]
def posList : List (Nat × Nat) := [(15001, 2), (15005, 3), (15006, 1), (15007, 1), (15010, 2), (15011, 2), (15013, 1), (15014, 1), (15015, 1), (15017, 2), (15019, 2), (15022, 1), (15023, 1), (15029, 1), (15031, 1), (15035, 2), (15037, 1), (15038, 1), (15045, 1), (15046, 1), (15047, 3), (15049, 2), (15053, 1), (15054, 1), (15055, 1), (15058, 2), (15061, 1), (15062, 3), (15063, 1), (15067, 2), (15069, 1), (15070, 1), (15071, 3), (15073, 2), (15074, 2), (15077, 1), (15078, 1), (15079, 1), (15085, 1), (15086, 1), (15087, 1), (15089, 2), (15094, 1), (15095, 1), (15097, 2), (15099, 2), (15101, 1), (15103, 1), (15105, 2), (15106, 2), (15109, 3), (15110, 1), (15113, 2), (15117, 1), (15118, 1), (15119, 1), (15121, 2), (15122, 2), (15126, 3), (15127, 1), (15130, 2), (15133, 1), (15134, 1), (15135, 3), (15137, 2), (15142, 1), (15143, 1), (15145, 2), (15149, 1), (15151, 1), (15154, 2), (15157, 1), (15158, 1), (15159, 1), (15161, 2), (15163, 2), (15166, 1), (15167, 1), (15169, 2), (15170, 2), (15171, 2), (15173, 1), (15179, 2), (15181, 3), (15182, 1), (15185, 2), (15189, 1), (15191, 1), (15193, 2), (15194, 2), (15197, 1), (15198, 1), (15199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero76F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos76F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck76F

#print axioms MonskyCheck76F.sel_zero76F
#print axioms MonskyCheck76F.sel_pos76F
