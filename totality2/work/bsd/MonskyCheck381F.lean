/-
  bsd/MonskyCheck381F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 76001 ≤ n ≤ 76200, the lists of
  bsd/MonskyCheck381, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero381F   s₂(n) = 0 for every n in zeroList
    sel_pos381F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck381F
open MonskyCheck MonskyFast

def zeroList : List Nat := [76002, 76003, 76010, 76017, 76033, 76035, 76051, 76057, 76058, 76065, 76067, 76074, 76082, 76083, 76091, 76099, 76106, 76114, 76121, 76123, 76130, 76137, 76138, 76147, 76154, 76155, 76161, 76163, 76169, 76170, 76179, 76186, 76187]
def posList : List (Nat × Nat) := [(76001, 2), (76006, 1), (76009, 2), (76011, 2), (76013, 1), (76015, 1), (76018, 2), (76019, 2), (76021, 1), (76022, 1), (76026, 2), (76027, 2), (76029, 1), (76030, 1), (76031, 1), (76034, 2), (76037, 3), (76038, 1), (76039, 1), (76042, 2), (76043, 2), (76045, 1), (76046, 1), (76047, 1), (76049, 2), (76053, 1), (76054, 3), (76055, 1), (76061, 1), (76062, 1), (76063, 1), (76066, 2), (76069, 1), (76070, 1), (76071, 1), (76073, 2), (76078, 1), (76079, 1), (76081, 2), (76085, 1), (76087, 1), (76089, 2), (76090, 2), (76093, 1), (76094, 1), (76098, 2), (76101, 1), (76102, 1), (76103, 1), (76105, 2), (76107, 2), (76110, 1), (76111, 1), (76115, 2), (76117, 1), (76118, 1), (76119, 1), (76126, 1), (76127, 1), (76129, 2), (76133, 1), (76134, 1), (76135, 1), (76139, 2), (76141, 1), (76142, 1), (76143, 1), (76145, 2), (76151, 3), (76153, 2), (76157, 1), (76159, 1), (76162, 4), (76165, 1), (76166, 1), (76173, 1), (76174, 3), (76177, 2), (76178, 2), (76181, 1), (76182, 3), (76183, 3), (76189, 1), (76190, 1), (76191, 1), (76193, 2), (76197, 1), (76198, 1), (76199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero381F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos381F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck381F

#print axioms MonskyCheck381F.sel_zero381F
#print axioms MonskyCheck381F.sel_pos381F
