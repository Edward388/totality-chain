/-
  bsd/Rank2Cert289.lean — T39 cycle 660 (goal G372): rank ≥ 2 for 2 of the 5 congruent curves in 58401–58600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert289
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (58466, (true, 353648, 1, 207414552), (true, 97216, 1, 24217200)),
   (58546, (true, 95922, 1, 23532864), (false, 9251728, 49, 426636627864))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert289

#print axioms Rank2Cert289.on_curve
#print axioms Rank2Cert289.indep
#print axioms Rank2Cert289.count
