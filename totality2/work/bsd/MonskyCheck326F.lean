/-
  bsd/MonskyCheck326F.lean — Monsky's 2-Selmer rank s₂(n) for the squarefree n with 65001 ≤ n ≤ 65200, the lists of
  bsd/MonskyCheck326, evaluated by rfl with MonskyFast.s2F (odd prime factors by trial division, so the evaluation
  stays within the default recursion depth and memory).
    sel_zero326F   s₂(n) = 0 for every n in zeroList
    sel_pos326F    s₂(n) = s for every (n, s) in posList
-/
import bsd.MonskyFast

namespace MonskyCheck326F
open MonskyCheck MonskyFast

def zeroList : List Nat := [65001, 65003, 65011, 65026, 65027, 65035, 65049, 65057, 65058, 65066, 65073, 65083, 65099, 65107, 65113, 65114, 65123, 65139, 65145, 65146, 65147, 65153, 65154, 65155, 65163, 65171, 65179, 65186, 65195]
def posList : List (Nat × Nat) := [(65002, 2), (65005, 3), (65006, 1), (65009, 2), (65010, 2), (65013, 1), (65014, 1), (65015, 1), (65017, 2), (65018, 2), (65019, 2), (65021, 3), (65022, 1), (65029, 1), (65030, 1), (65031, 3), (65033, 2), (65037, 1), (65038, 1), (65039, 1), (65041, 4), (65042, 4), (65045, 3), (65046, 1), (65047, 1), (65051, 2), (65053, 1), (65054, 1), (65055, 1), (65059, 2), (65062, 1), (65063, 1), (65069, 1), (65071, 1), (65074, 2), (65077, 1), (65078, 1), (65081, 2), (65082, 2), (65085, 1), (65086, 3), (65087, 3), (65089, 2), (65090, 2), (65091, 2), (65093, 1), (65094, 1), (65095, 1), (65101, 1), (65102, 1), (65103, 1), (65105, 2), (65109, 1), (65110, 1), (65111, 1), (65117, 3), (65118, 1), (65119, 1), (65122, 2), (65126, 1), (65127, 1), (65129, 2), (65130, 2), (65131, 2), (65134, 1), (65135, 1), (65137, 2), (65138, 2), (65141, 1), (65143, 1), (65149, 1), (65157, 1), (65158, 1), (65159, 3), (65161, 4), (65162, 2), (65165, 1), (65166, 1), (65167, 1), (65173, 1), (65174, 1), (65177, 2), (65181, 1), (65182, 1), (65183, 1), (65185, 2), (65189, 1), (65190, 1), (65191, 1), (65193, 2), (65194, 2), (65197, 1), (65198, 3), (65199, 1)]

set_option maxRecDepth 100000 in
theorem sel_zero326F : zeroList.all (fun n => Nat.beq (s2F n) 0) = true := rfl

set_option maxRecDepth 100000 in
theorem sel_pos326F : posList.all (fun (n, s) => Nat.beq (s2F n) s) = true := rfl

end MonskyCheck326F

#print axioms MonskyCheck326F.sel_zero326F
#print axioms MonskyCheck326F.sel_pos326F
