/-
  bsd/Rank2Cert1143.lean — T39 cycle 2642 (goal G900): rank ≥ 2 for 3 of the 6 congruent curves in 229201–229400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1143
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (229299, (true, 7708827, 1, 21393913716), (true, 5994531, 5, 4292084196)),
   (229313, (true, 297025, 1, 102887280), (false, 14272223, 48, 1995255175375)),
   (229354, (true, 1822740307921, 2230, 1919557683281203719), (true, 1012329401, 50, 26544721129101))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1143

#print axioms Rank2Cert1143.on_curve
#print axioms Rank2Cert1143.indep
#print axioms Rank2Cert1143.count
