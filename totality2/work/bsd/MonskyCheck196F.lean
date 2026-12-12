/-
  bsd/MonskyCheck196F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 39001 ≤ n ≤ 39200, the lists of
  bsd/MonskyCheck196, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero196F   s₂(n) = 0 for every n in zeroList
    sel_pos196F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck196F
open MonskyCheck MonskyFast

def zeroList : List Nat := [39001, 39002, 39003, 39009, 39010, 39017, 39018, 39019, 39043, 39058, 39059, 39081, 39082, 39091, 39107, 39115, 39129, 39131, 39139, 39147, 39162, 39163, 39170, 39171, 39178, 39193, 39194]
def posList : List (Nat × Nat) := [(39005, 3), (39007, 1), (39011, 2), (39013, 1), (39014, 1), (39021, 1), (39022, 1), (39023, 1), (39026, 2), (39027, 2), (39029, 1), (39030, 1), (39031, 3), (39034, 2), (39035, 2), (39037, 1), (39038, 1), (39041, 2), (39045, 1), (39046, 1), (39047, 1), (39049, 4), (39054, 1), (39055, 1), (39057, 2), (39061, 1), (39062, 1), (39063, 1), (39065, 4), (39066, 2), (39067, 2), (39070, 1), (39071, 1), (39073, 4), (39074, 2), (39077, 1), (39079, 1), (39085, 1), (39086, 1), (39089, 2), (39090, 2), (39093, 1), (39094, 1), (39095, 1), (39097, 2), (39098, 2), (39099, 2), (39101, 1), (39103, 1), (39106, 2), (39109, 3), (39110, 1), (39111, 1), (39113, 2), (39117, 1), (39118, 1), (39119, 1), (39121, 2), (39122, 2), (39126, 1), (39127, 1), (39130, 2), (39133, 1), (39134, 1), (39135, 1), (39137, 2), (39138, 2), (39142, 1), (39143, 1), (39145, 2), (39149, 1), (39153, 2), (39154, 2), (39155, 2), (39157, 1), (39158, 1), (39161, 2), (39165, 1), (39166, 1), (39167, 1), (39169, 2), (39173, 1), (39174, 3), (39179, 2), (39181, 1), (39182, 1), (39183, 1), (39185, 2), (39187, 2), (39189, 1), (39190, 1), (39191, 1), (39197, 1), (39198, 1), (39199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero196F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos196F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck196F

#print axioms MonskyCheck196F.sel_zero196F
#print axioms MonskyCheck196F.sel_pos196F
