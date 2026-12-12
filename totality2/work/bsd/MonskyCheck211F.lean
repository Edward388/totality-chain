/-
  bsd/MonskyCheck211F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 42001 ≤ n ≤ 42200, the lists of
  bsd/MonskyCheck211, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero211F   s₂(n) = 0 for every n in zeroList
    sel_pos211F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck211F
open MonskyCheck MonskyFast

def zeroList : List Nat := [42009, 42019, 42026, 42027, 42033, 42043, 42051, 42059, 42065, 42082, 42083, 42097, 42099, 42105, 42106, 42107, 42114, 42115, 42122, 42123, 42131, 42139, 42146, 42153, 42162, 42170, 42171, 42179, 42186, 42187]
def posList : List (Nat × Nat) := [(42001, 2), (42002, 2), (42005, 3), (42006, 1), (42007, 1), (42010, 2), (42011, 2), (42013, 1), (42014, 1), (42015, 1), (42017, 2), (42018, 2), (42022, 1), (42023, 1), (42029, 3), (42031, 1), (42034, 2), (42035, 2), (42037, 1), (42038, 1), (42041, 4), (42045, 1), (42046, 1), (42047, 1), (42049, 2), (42053, 1), (42054, 1), (42055, 1), (42058, 2), (42061, 1), (42062, 1), (42063, 1), (42067, 2), (42069, 1), (42070, 1), (42071, 1), (42073, 2), (42074, 2), (42077, 1), (42078, 1), (42079, 1), (42085, 1), (42086, 1), (42087, 1), (42089, 2), (42090, 2), (42094, 1), (42095, 1), (42098, 2), (42101, 1), (42103, 3), (42109, 1), (42110, 1), (42113, 2), (42117, 1), (42118, 1), (42119, 1), (42121, 2), (42126, 1), (42127, 3), (42130, 2), (42133, 1), (42134, 1), (42137, 2), (42141, 1), (42142, 1), (42143, 1), (42145, 2), (42149, 1), (42151, 1), (42154, 2), (42155, 2), (42157, 1), (42158, 1), (42159, 1), (42161, 2), (42163, 2), (42166, 1), (42167, 1), (42169, 2), (42173, 3), (42177, 2), (42178, 2), (42181, 1), (42182, 1), (42185, 2), (42190, 1), (42191, 3), (42193, 2), (42195, 2), (42197, 1), (42198, 1), (42199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero211F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos211F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck211F

#print axioms MonskyCheck211F.sel_zero211F
#print axioms MonskyCheck211F.sel_pos211F
