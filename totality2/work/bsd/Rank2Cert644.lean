/-
  bsd/Rank2Cert644.lean — T39 cycle 1480 (goal G835): rank ≥ 2 for 2 of the 6 congruent curves in 129401–129600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert644
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (129426, (true, 542124, 1, 387618660), (true, 137853, 1, 17620857)),
   (129506, (true, 1211913, 2, 1206134853), (true, 1501880344318201, 33652, 57925849738582605564045))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert644

#print axioms Rank2Cert644.on_curve
#print axioms Rank2Cert644.indep
#print axioms Rank2Cert644.count
