/-
  bsd/MonskyCheck431F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 86001 ≤ n ≤ 86200, the lists of
  bsd/MonskyCheck431, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero431F   s₂(n) = 0 for every n in zeroList
    sel_pos431F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck431F
open MonskyCheck MonskyFast

def zeroList : List Nat := [86003, 86010, 86011, 86026, 86027, 86033, 86034, 86035, 86041, 86043, 86065, 86074, 86081, 86082, 86083, 86091, 86099, 86106, 86115, 86129, 86131, 86138, 86145, 86146, 86162, 86163, 86169, 86171, 86177, 86178, 86179, 86185, 86186]
def posList : List (Nat × Nat) := [(86001, 2), (86002, 2), (86005, 1), (86006, 1), (86007, 1), (86009, 2), (86014, 1), (86015, 1), (86017, 2), (86018, 2), (86019, 2), (86023, 3), (86029, 1), (86030, 1), (86037, 1), (86038, 1), (86039, 1), (86042, 2), (86045, 3), (86046, 1), (86047, 1), (86051, 2), (86053, 1), (86054, 3), (86055, 1), (86057, 2), (86059, 2), (86061, 1), (86062, 1), (86063, 1), (86066, 2), (86069, 1), (86070, 1), (86071, 1), (86073, 2), (86077, 1), (86078, 1), (86079, 1), (86086, 3), (86087, 3), (86089, 2), (86090, 2), (86095, 1), (86097, 2), (86098, 2), (86101, 1), (86102, 1), (86105, 2), (86107, 2), (86109, 1), (86110, 1), (86111, 1), (86113, 2), (86114, 2), (86117, 1), (86118, 1), (86119, 1), (86123, 2), (86126, 1), (86127, 1), (86133, 1), (86134, 1), (86135, 1), (86137, 2), (86141, 1), (86143, 1), (86147, 2), (86149, 1), (86153, 2), (86154, 2), (86155, 2), (86158, 1), (86159, 1), (86161, 2), (86165, 1), (86167, 3), (86170, 2), (86173, 3), (86174, 1), (86181, 1), (86182, 1), (86183, 1), (86187, 2), (86189, 1), (86194, 2), (86195, 2), (86197, 1), (86198, 1), (86199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero431F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos431F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck431F

#print axioms MonskyCheck431F.sel_zero431F
#print axioms MonskyCheck431F.sel_pos431F
