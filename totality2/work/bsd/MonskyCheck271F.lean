/-
  bsd/MonskyCheck271F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 54001 ≤ n ≤ 54200, the lists of
  bsd/MonskyCheck271, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero271F   s₂(n) = 0 for every n in zeroList
    sel_pos271F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck271F
open MonskyCheck MonskyFast

def zeroList : List Nat := [54002, 54010, 54011, 54017, 54019, 54026, 54042, 54051, 54057, 54058, 54059, 54065, 54066, 54074, 54083, 54091, 54098, 54105, 54107, 54114, 54115, 54122, 54123, 54129, 54130, 54137, 54138, 54139, 54154, 54163, 54169, 54170, 54177, 54186, 54187, 54195]
def posList : List (Nat × Nat) := [(54001, 2), (54003, 2), (54005, 1), (54006, 3), (54007, 1), (54013, 1), (54014, 3), (54015, 1), (54021, 1), (54022, 1), (54023, 3), (54029, 3), (54030, 3), (54031, 1), (54033, 2), (54034, 2), (54035, 2), (54037, 1), (54038, 1), (54039, 1), (54041, 2), (54046, 1), (54049, 2), (54053, 1), (54055, 1), (54061, 1), (54062, 1), (54067, 2), (54069, 1), (54070, 1), (54071, 1), (54073, 2), (54077, 3), (54078, 1), (54079, 1), (54082, 2), (54085, 3), (54086, 1), (54089, 2), (54093, 1), (54094, 1), (54095, 3), (54097, 2), (54101, 1), (54102, 1), (54103, 1), (54106, 2), (54109, 1), (54110, 1), (54111, 1), (54113, 2), (54118, 1), (54119, 1), (54121, 2), (54127, 1), (54131, 2), (54133, 1), (54134, 1), (54141, 1), (54142, 1), (54143, 1), (54146, 2), (54147, 2), (54149, 3), (54151, 1), (54155, 2), (54157, 1), (54158, 1), (54159, 1), (54161, 4), (54165, 1), (54166, 1), (54167, 1), (54173, 3), (54174, 1), (54178, 2), (54179, 2), (54181, 1), (54182, 1), (54183, 1), (54185, 2), (54190, 1), (54191, 3), (54193, 2), (54197, 1), (54199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero271F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos271F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck271F

#print axioms MonskyCheck271F.sel_zero271F
#print axioms MonskyCheck271F.sel_pos271F
