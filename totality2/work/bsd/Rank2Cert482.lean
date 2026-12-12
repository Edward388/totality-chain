/-
  bsd/Rank2Cert482.lean — T39 cycle 1124 (goal G742): rank ≥ 2 for 4 of the 8 congruent curves in 97001–97200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert482
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (97026, (true, 127308, 1, 29408148), (true, 1665613, 3, 1830508687)),
   (97130, (false, 2035220, 63, 549963815500), (true, 165753280, 39, 967612461200)),
   (97185, (true, 279775, 1, 138768400), (false, 883025, 123, 1381643134300)),
   (97194, (true, 2719201, 2, 4437895985), (true, 99372, 1, 6522516))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert482

#print axioms Rank2Cert482.on_curve
#print axioms Rank2Cert482.indep
#print axioms Rank2Cert482.count
