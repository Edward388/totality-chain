/-
  bsd/MonskyCheck151F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 30001 ≤ n ≤ 30200, the lists of
  bsd/MonskyCheck151, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero151F   s₂(n) = 0 for every n in zeroList
    sel_pos151F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck151F
open MonskyCheck MonskyFast

def zeroList : List Nat := [30001, 30011, 30018, 30026, 30035, 30041, 30058, 30059, 30065, 30066, 30067, 30074, 30090, 30091, 30098, 30106, 30115, 30121, 30122, 30130, 30138, 30139, 30147, 30154, 30155, 30162, 30170, 30171, 30179, 30187]
def posList : List (Nat × Nat) := [(30002, 2), (30003, 2), (30005, 1), (30007, 1), (30009, 2), (30010, 2), (30013, 1), (30014, 1), (30017, 2), (30019, 2), (30021, 1), (30022, 3), (30023, 1), (30027, 2), (30029, 1), (30030, 1), (30031, 1), (30034, 2), (30038, 1), (30039, 1), (30043, 2), (30045, 1), (30046, 1), (30047, 1), (30049, 2), (30053, 3), (30054, 1), (30055, 1), (30057, 2), (30061, 1), (30062, 1), (30063, 1), (30070, 1), (30071, 1), (30073, 2), (30077, 1), (30079, 1), (30081, 2), (30083, 2), (30085, 1), (30089, 2), (30093, 1), (30094, 3), (30095, 1), (30097, 2), (30099, 2), (30101, 1), (30102, 1), (30103, 1), (30107, 2), (30109, 1), (30110, 1), (30111, 1), (30113, 2), (30117, 1), (30119, 1), (30126, 1), (30127, 1), (30131, 2), (30133, 1), (30134, 1), (30137, 2), (30142, 3), (30143, 1), (30145, 2), (30146, 2), (30149, 1), (30151, 1), (30157, 1), (30158, 1), (30161, 2), (30163, 2), (30165, 1), (30166, 1), (30167, 1), (30169, 2), (30173, 1), (30174, 1), (30178, 2), (30181, 1), (30182, 1), (30183, 1), (30185, 2), (30189, 1), (30190, 1), (30191, 1), (30193, 2), (30194, 2), (30197, 1), (30198, 1), (30199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero151F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos151F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck151F

#print axioms MonskyCheck151F.sel_zero151F
#print axioms MonskyCheck151F.sel_pos151F
