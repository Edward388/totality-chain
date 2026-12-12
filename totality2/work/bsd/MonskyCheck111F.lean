/-
  bsd/MonskyCheck111F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 22001 ≤ n ≤ 22200, the lists of
  bsd/MonskyCheck111, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero111F   s₂(n) = 0 for every n in zeroList
    sel_pos111F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck111F
open MonskyCheck MonskyFast

def zeroList : List Nat := [22002, 22003, 22011, 22018, 22027, 22033, 22035, 22043, 22051, 22066, 22067, 22074, 22082, 22089, 22091, 22097, 22115, 22121, 22123, 22130, 22138, 22145, 22146, 22147, 22154, 22155, 22170, 22171, 22177, 22178, 22186, 22195]
def posList : List (Nat × Nat) := [(22006, 1), (22007, 1), (22009, 2), (22010, 2), (22013, 1), (22015, 1), (22017, 2), (22019, 2), (22026, 2), (22029, 1), (22030, 1), (22031, 1), (22034, 2), (22037, 1), (22038, 3), (22039, 1), (22042, 2), (22045, 3), (22046, 1), (22047, 1), (22049, 2), (22053, 1), (22054, 1), (22055, 3), (22057, 2), (22058, 2), (22061, 1), (22062, 1), (22063, 1), (22065, 2), (22069, 3), (22070, 1), (22071, 1), (22073, 2), (22078, 1), (22079, 1), (22081, 2), (22083, 2), (22085, 1), (22087, 1), (22093, 1), (22094, 1), (22098, 2), (22101, 1), (22102, 1), (22105, 2), (22106, 2), (22107, 2), (22109, 1), (22110, 1), (22111, 1), (22114, 2), (22117, 3), (22118, 1), (22119, 1), (22126, 1), (22127, 3), (22129, 2), (22133, 1), (22134, 3), (22135, 1), (22137, 2), (22141, 1), (22142, 1), (22151, 1), (22153, 2), (22157, 1), (22159, 1), (22161, 2), (22162, 2), (22163, 2), (22165, 1), (22166, 1), (22169, 2), (22173, 1), (22174, 1), (22179, 2), (22181, 3), (22182, 3), (22183, 1), (22187, 2), (22189, 1), (22190, 1), (22191, 1), (22193, 2), (22198, 1), (22199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero111F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos111F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck111F

#print axioms MonskyCheck111F.sel_zero111F
#print axioms MonskyCheck111F.sel_pos111F
