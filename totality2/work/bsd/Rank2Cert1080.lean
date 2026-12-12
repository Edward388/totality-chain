/-
  bsd/Rank2Cert1080.lean — T39 cycle 2516 (goal G894): rank ≥ 2 for 3 of the 7 congruent curves in 216601–216800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1080
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (216699, (false, 11215631, 20, 287847489097), (true, 218318811, 31, 968449161240)),
   (216762, (true, 532350, 1, 354758040), (true, 354662641935121, 2560, 6679126724499359334919)),
   (216795, (false, 1725339, 31, 273649700016), (true, 8075396955, 1, 725681112066000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1080

#print axioms Rank2Cert1080.on_curve
#print axioms Rank2Cert1080.indep
#print axioms Rank2Cert1080.count
