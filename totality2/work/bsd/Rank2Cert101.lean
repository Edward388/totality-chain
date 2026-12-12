/-
  bsd/Rank2Cert101.lean — T39 cycle 452 (goal G169): rank ≥ 2 for 4 of the 6 congruent curves in 20801–21000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert101
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (20922, (true, 697686, 5, 385662816), (true, 3136716, 5, 5477587236)),
   (20930, (false, 14, 3, 704816), (true, 2579850, 11, 790007400)),
   (20945, (true, 1640384, 7, 1638970248), (true, 90345025, 38, 809181418425)),
   (20962, (true, 19460350, 17, 81581550960), (false, 3177108206, 1155, 1565998810741072))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert101

#print axioms Rank2Cert101.on_curve
#print axioms Rank2Cert101.indep
#print axioms Rank2Cert101.count
