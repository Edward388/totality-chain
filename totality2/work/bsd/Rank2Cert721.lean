/-
  bsd/Rank2Cert721.lean — T39 cycle 1634 (goal G844): rank ≥ 2 for 4 of the 7 congruent curves in 144801–145000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert721
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (144809, (true, 159607, 1, 26813976), (false, 1526623, 4, 2153450481)),
   (144826, (true, 1133638, 1, 1197121728), (true, 7105725, 7, 966220695)),
   (144969, (true, 21999132, 11, 62271242406), (false, 5848953, 7, 9748884816)),
   (144970, (true, 178605, 1, 44088975), (true, 983725, 1, 965034225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert721

#print axioms Rank2Cert721.on_curve
#print axioms Rank2Cert721.indep
#print axioms Rank2Cert721.count
