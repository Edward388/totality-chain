/-
  bsd/Rank2Cert452.lean — T39 cycle 1058 (goal G703): rank ≥ 2 for 4 of the 10 congruent curves in 91001–91200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert452
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (91001, (true, 2948089, 5, 3219313188), (true, 2094417, 4, 2178808281)),
   (91065, (false, 40978340, 29, 414175152950), (false, 158386865, 107, 12969061487200)),
   (91154, (true, 126002, 1, 30879024), (true, 616896, 1, 479208240)),
   (91177, (true, 175273, 1, 62669040), (true, 323167387598449, 42060, 5034185454589366534793))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert452

#print axioms Rank2Cert452.on_curve
#print axioms Rank2Cert452.indep
#print axioms Rank2Cert452.count
