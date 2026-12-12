/-
  bsd/MonskyCheck356F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 71001 ≤ n ≤ 71200, the lists of
  bsd/MonskyCheck356, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero356F   s₂(n) = 0 for every n in zeroList
    sel_pos356F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck356F
open MonskyCheck MonskyFast

def zeroList : List Nat := [71002, 71011, 71018, 71033, 71034, 71035, 71041, 71051, 71059, 71066, 71083, 71090, 71098, 71121, 71122, 71123, 71130, 71146, 71147, 71162, 71171, 71178, 71179, 71185, 71187, 71193, 71194]
def posList : List (Nat × Nat) := [(71003, 2), (71005, 1), (71006, 1), (71007, 1), (71009, 2), (71013, 1), (71014, 1), (71015, 1), (71017, 2), (71021, 1), (71022, 1), (71023, 1), (71026, 4), (71029, 1), (71030, 1), (71031, 1), (71038, 1), (71039, 1), (71042, 2), (71043, 2), (71045, 1), (71047, 1), (71049, 2), (71053, 1), (71054, 1), (71057, 2), (71058, 2), (71061, 1), (71062, 1), (71063, 1), (71065, 2), (71067, 2), (71069, 1), (71070, 1), (71071, 1), (71074, 2), (71077, 1), (71078, 1), (71079, 1), (71081, 2), (71085, 1), (71086, 1), (71087, 1), (71089, 2), (71093, 1), (71095, 3), (71097, 2), (71101, 3), (71102, 3), (71103, 1), (71105, 2), (71106, 2), (71107, 2), (71110, 1), (71111, 5), (71113, 2), (71115, 2), (71119, 1), (71126, 1), (71129, 2), (71131, 2), (71133, 1), (71134, 1), (71135, 1), (71137, 2), (71138, 2), (71139, 2), (71141, 1), (71142, 3), (71143, 1), (71151, 1), (71153, 2), (71155, 2), (71157, 1), (71158, 1), (71159, 1), (71161, 2), (71165, 1), (71166, 1), (71167, 1), (71169, 2), (71170, 2), (71173, 1), (71174, 3), (71177, 2), (71182, 1), (71183, 1), (71186, 2), (71189, 1), (71191, 1), (71195, 2), (71198, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero356F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos356F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck356F

#print axioms MonskyCheck356F.sel_zero356F
#print axioms MonskyCheck356F.sel_pos356F
