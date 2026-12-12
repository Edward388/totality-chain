/-
  bsd/MonskyCheck286F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 57001 ≤ n ≤ 57200, the lists of
  bsd/MonskyCheck286, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero286F   s₂(n) = 0 for every n in zeroList
    sel_pos286F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck286F
open MonskyCheck MonskyFast

def zeroList : List Nat := [57003, 57009, 57010, 57011, 57017, 57018, 57019, 57034, 57035, 57057, 57059, 57066, 57081, 57082, 57098, 57107, 57115, 57129, 57130, 57131, 57138, 57139, 57146, 57153, 57162, 57163, 57170, 57171, 57178, 57179, 57187, 57194]
def posList : List (Nat × Nat) := [(57001, 2), (57002, 2), (57005, 1), (57007, 1), (57013, 1), (57014, 1), (57021, 1), (57022, 1), (57023, 3), (57026, 2), (57027, 2), (57029, 1), (57030, 1), (57031, 1), (57037, 1), (57039, 1), (57041, 2), (57043, 4), (57045, 1), (57046, 1), (57047, 1), (57049, 4), (57053, 1), (57054, 1), (57055, 1), (57058, 2), (57061, 1), (57062, 1), (57063, 1), (57065, 2), (57067, 2), (57070, 1), (57071, 1), (57073, 2), (57074, 2), (57077, 1), (57079, 1), (57083, 2), (57086, 1), (57089, 2), (57090, 2), (57091, 2), (57093, 1), (57094, 1), (57095, 1), (57097, 2), (57099, 2), (57101, 1), (57102, 1), (57103, 1), (57106, 2), (57109, 3), (57110, 1), (57111, 1), (57113, 2), (57117, 3), (57118, 1), (57119, 1), (57126, 1), (57127, 1), (57133, 1), (57135, 3), (57137, 2), (57142, 1), (57143, 1), (57145, 2), (57147, 2), (57149, 1), (57151, 1), (57155, 2), (57157, 3), (57158, 1), (57161, 2), (57165, 1), (57166, 1), (57167, 1), (57169, 2), (57173, 1), (57174, 1), (57181, 1), (57182, 1), (57185, 2), (57189, 1), (57190, 1), (57191, 1), (57193, 2), (57197, 1), (57198, 1), (57199, 3)]

set_option maxRecDepth 100000 in
theorem sel_zero286F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos286F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck286F

#print axioms MonskyCheck286F.sel_zero286F
#print axioms MonskyCheck286F.sel_pos286F
