/-
  bsd/MonskyCheck256F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 51001 ≤ n ≤ 51200, the lists of
  bsd/MonskyCheck256, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero256F   s₂(n) = 0 for every n in zeroList
    sel_pos256F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck256F
open MonskyCheck MonskyFast

def zeroList : List Nat := [51002, 51010, 51011, 51027, 51033, 51035, 51041, 51042, 51043, 51059, 51065, 51067, 51073, 51081, 51082, 51090, 51091, 51098, 51099, 51105, 51106, 51114, 51115, 51130, 51131, 51139, 51146, 51155, 51161, 51162, 51170, 51171, 51178, 51194, 51195]
def posList : List (Nat × Nat) := [(51001, 2), (51006, 1), (51007, 1), (51013, 1), (51014, 1), (51015, 1), (51017, 4), (51018, 2), (51019, 2), (51022, 1), (51023, 3), (51026, 2), (51029, 1), (51031, 1), (51034, 2), (51037, 3), (51045, 1), (51046, 1), (51047, 1), (51049, 2), (51051, 2), (51053, 1), (51054, 1), (51055, 1), (51061, 1), (51063, 1), (51069, 1), (51070, 1), (51071, 1), (51074, 2), (51077, 3), (51078, 1), (51079, 1), (51083, 2), (51085, 1), (51086, 1), (51087, 1), (51089, 2), (51094, 3), (51095, 3), (51097, 2), (51101, 3), (51103, 1), (51109, 1), (51110, 1), (51113, 2), (51117, 1), (51118, 1), (51119, 1), (51121, 2), (51122, 2), (51123, 2), (51126, 3), (51127, 1), (51133, 1), (51134, 1), (51135, 1), (51137, 2), (51141, 1), (51142, 1), (51143, 3), (51145, 2), (51149, 1), (51151, 1), (51154, 2), (51157, 1), (51158, 1), (51159, 1), (51163, 2), (51166, 1), (51167, 1), (51169, 2), (51173, 1), (51177, 2), (51179, 2), (51181, 1), (51182, 1), (51185, 2), (51186, 2), (51187, 2), (51189, 1), (51190, 1), (51191, 1), (51193, 2), (51197, 1), (51198, 1), (51199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero256F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos256F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck256F

#print axioms MonskyCheck256F.sel_zero256F
#print axioms MonskyCheck256F.sel_pos256F
