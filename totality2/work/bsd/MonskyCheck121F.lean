/-
  bsd/MonskyCheck121F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 24001 ≤ n ≤ 24200, the lists of
  bsd/MonskyCheck121, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero121F   s₂(n) = 0 for every n in zeroList
    sel_pos121F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck121F
open MonskyCheck MonskyFast

def zeroList : List Nat := [24002, 24009, 24018, 24019, 24026, 24027, 24033, 24034, 24035, 24043, 24058, 24067, 24073, 24074, 24083, 24090, 24091, 24105, 24106, 24107, 24114, 24115, 24123, 24130, 24131, 24153, 24154, 24162, 24163, 24170, 24177, 24178, 24179, 24185, 24186, 24195]
def posList : List (Nat × Nat) := [(24001, 2), (24005, 3), (24006, 1), (24007, 1), (24011, 2), (24013, 1), (24014, 1), (24015, 1), (24017, 2), (24022, 1), (24023, 1), (24029, 1), (24031, 1), (24038, 1), (24041, 2), (24042, 2), (24045, 1), (24046, 1), (24047, 1), (24049, 2), (24051, 2), (24053, 1), (24054, 1), (24055, 1), (24061, 1), (24062, 1), (24063, 1), (24065, 2), (24069, 1), (24070, 1), (24071, 1), (24077, 1), (24078, 1), (24081, 2), (24082, 2), (24085, 1), (24086, 1), (24087, 1), (24089, 2), (24094, 1), (24095, 1), (24097, 2), (24098, 2), (24099, 2), (24101, 1), (24103, 1), (24109, 1), (24110, 1), (24113, 2), (24117, 1), (24118, 1), (24119, 3), (24121, 2), (24122, 2), (24126, 1), (24127, 1), (24133, 1), (24134, 1), (24135, 3), (24137, 2), (24139, 2), (24141, 1), (24142, 1), (24143, 1), (24145, 2), (24146, 2), (24149, 1), (24151, 1), (24155, 2), (24158, 1), (24159, 1), (24161, 2), (24166, 3), (24169, 2), (24171, 2), (24173, 1), (24181, 1), (24182, 1), (24189, 1), (24190, 3), (24191, 1), (24193, 2), (24194, 2), (24197, 1), (24198, 1), (24199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero121F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos121F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck121F

#print axioms MonskyCheck121F.sel_zero121F
#print axioms MonskyCheck121F.sel_pos121F
