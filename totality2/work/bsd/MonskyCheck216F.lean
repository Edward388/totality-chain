/-
  bsd/MonskyCheck216F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 43001 ≤ n ≤ 43200, the lists of
  bsd/MonskyCheck216, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero216F   s₂(n) = 0 for every n in zeroList
    sel_pos216F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck216F
open MonskyCheck MonskyFast

def zeroList : List Nat := [43003, 43017, 43018, 43019, 43034, 43041, 43051, 43067, 43073, 43081, 43082, 43090, 43091, 43107, 43114, 43115, 43121, 43122, 43123, 43130, 43131, 43139, 43153, 43161, 43162, 43163, 43171, 43178, 43179, 43186, 43187, 43195]
def posList : List (Nat × Nat) := [(43001, 2), (43005, 1), (43006, 1), (43007, 1), (43009, 2), (43010, 2), (43013, 1), (43014, 3), (43015, 1), (43021, 1), (43023, 1), (43026, 2), (43027, 2), (43030, 1), (43031, 1), (43033, 2), (43035, 2), (43037, 1), (43039, 1), (43042, 2), (43043, 2), (43045, 3), (43046, 1), (43049, 2), (43053, 1), (43054, 1), (43055, 1), (43057, 2), (43058, 2), (43059, 2), (43062, 3), (43063, 1), (43066, 2), (43069, 1), (43070, 1), (43077, 1), (43078, 1), (43079, 1), (43085, 1), (43086, 1), (43087, 1), (43089, 2), (43093, 1), (43094, 1), (43097, 2), (43098, 2), (43099, 2), (43102, 1), (43103, 1), (43105, 2), (43106, 2), (43109, 1), (43111, 1), (43113, 2), (43117, 1), (43118, 1), (43126, 1), (43127, 1), (43129, 2), (43133, 1), (43134, 1), (43135, 1), (43138, 2), (43141, 1), (43142, 1), (43143, 1), (43145, 2), (43147, 2), (43149, 1), (43151, 1), (43154, 2), (43157, 1), (43158, 1), (43159, 1), (43165, 3), (43166, 1), (43167, 1), (43170, 2), (43174, 1), (43177, 2), (43181, 1), (43183, 3), (43185, 2), (43189, 1), (43190, 1), (43193, 2), (43194, 2), (43198, 1), (43199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero216F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos216F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck216F

#print axioms MonskyCheck216F.sel_zero216F
#print axioms MonskyCheck216F.sel_pos216F
