/-
  bsd/Rank2Cert66.lean — T39 cycle 411 (goal G128): rank ≥ 2 for 4 of the 6 congruent curves in 13801–14000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert66
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (13801, (true, 65499653041, 2178, 524507102717185), (true, 1419254929, 186, 50351160052655)),
   (13890, (true, 1286214, 5, 1404545688), (false, 32076810, 49, 51689334600)),
   (13921, (true, 332813795761825921, 4832760, 41011205518078176682406719), (true, 41180982052081, 52969, 83748794978187807600)),
   (13930, (true, 2673566, 11, 3393360936), (true, 25270, 1, 3351600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert66

#print axioms Rank2Cert66.on_curve
#print axioms Rank2Cert66.indep
#print axioms Rank2Cert66.count
