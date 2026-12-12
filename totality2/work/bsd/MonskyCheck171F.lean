/-
  bsd/MonskyCheck171F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 34001 ≤ n ≤ 34200, the lists of
  bsd/MonskyCheck171, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero171F   s₂(n) = 0 for every n in zeroList
    sel_pos171F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck171F
open MonskyCheck MonskyFast

def zeroList : List Nat := [34003, 34010, 34017, 34019, 34027, 34034, 34042, 34051, 34058, 34067, 34089, 34091, 34098, 34106, 34107, 34114, 34115, 34123, 34130, 34139, 34147, 34154, 34162, 34170, 34171, 34177, 34179, 34186, 34187, 34194, 34195]
def posList : List (Nat × Nat) := [(34005, 1), (34007, 1), (34009, 2), (34013, 1), (34014, 1), (34015, 1), (34018, 2), (34021, 3), (34022, 1), (34023, 1), (34026, 2), (34030, 3), (34031, 1), (34033, 2), (34035, 2), (34037, 1), (34039, 1), (34041, 2), (34043, 2), (34045, 1), (34046, 1), (34049, 2), (34053, 1), (34054, 1), (34057, 2), (34059, 2), (34061, 1), (34062, 1), (34063, 3), (34066, 2), (34069, 1), (34070, 1), (34071, 1), (34073, 2), (34077, 1), (34078, 1), (34079, 1), (34081, 2), (34082, 2), (34085, 1), (34086, 1), (34087, 1), (34090, 2), (34093, 1), (34094, 1), (34095, 1), (34097, 2), (34099, 2), (34103, 1), (34105, 2), (34109, 1), (34111, 1), (34113, 2), (34117, 1), (34118, 1), (34121, 2), (34126, 1), (34127, 1), (34129, 2), (34131, 2), (34133, 1), (34134, 3), (34135, 1), (34141, 1), (34142, 1), (34143, 1), (34145, 2), (34149, 1), (34151, 1), (34157, 1), (34158, 1), (34159, 1), (34161, 2), (34163, 2), (34165, 1), (34166, 1), (34167, 1), (34169, 2), (34174, 1), (34178, 2), (34181, 1), (34183, 1), (34185, 2), (34189, 1), (34190, 1), (34193, 2), (34197, 1), (34198, 1), (34199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero171F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos171F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck171F

#print axioms MonskyCheck171F.sel_zero171F
#print axioms MonskyCheck171F.sel_pos171F
