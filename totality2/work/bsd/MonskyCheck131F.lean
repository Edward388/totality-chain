/-
  bsd/MonskyCheck131F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 26001 ≤ n ≤ 26200, the lists of
  bsd/MonskyCheck131, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero131F   s₂(n) = 0 for every n in zeroList
    sel_pos131F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck131F
open MonskyCheck MonskyFast

def zeroList : List Nat := [26003, 26034, 26042, 26043, 26058, 26074, 26081, 26083, 26097, 26099, 26105, 26106, 26107, 26114, 26121, 26122, 26137, 26138, 26169, 26170, 26171, 26178, 26179, 26186, 26187, 26193]
def posList : List (Nat × Nat) := [(26002, 2), (26005, 1), (26006, 1), (26007, 1), (26009, 2), (26013, 3), (26014, 1), (26017, 2), (26018, 2), (26021, 1), (26022, 1), (26023, 1), (26027, 2), (26029, 1), (26030, 1), (26031, 1), (26033, 2), (26035, 2), (26038, 1), (26039, 1), (26041, 2), (26045, 3), (26049, 2), (26051, 2), (26053, 1), (26054, 1), (26057, 2), (26059, 2), (26061, 1), (26062, 1), (26063, 1), (26065, 2), (26066, 2), (26067, 2), (26069, 1), (26070, 1), (26077, 1), (26078, 3), (26079, 1), (26085, 1), (26086, 1), (26087, 1), (26089, 2), (26090, 2), (26093, 3), (26094, 1), (26095, 1), (26098, 2), (26101, 1), (26102, 1), (26103, 1), (26110, 1), (26111, 1), (26113, 2), (26115, 2), (26119, 1), (26123, 2), (26126, 1), (26129, 2), (26130, 2), (26131, 2), (26133, 1), (26134, 1), (26135, 1), (26139, 2), (26141, 1), (26142, 1), (26143, 1), (26146, 4), (26147, 2), (26149, 1), (26151, 1), (26153, 2), (26155, 2), (26157, 1), (26158, 1), (26159, 1), (26161, 2), (26162, 2), (26165, 1), (26167, 1), (26173, 1), (26174, 1), (26177, 2), (26182, 1), (26183, 1), (26185, 2), (26189, 1), (26191, 1), (26194, 2), (26197, 1), (26198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero131F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos131F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck131F

#print axioms MonskyCheck131F.sel_zero131F
#print axioms MonskyCheck131F.sel_pos131F
