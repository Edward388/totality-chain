/-
  bsd/Rank2Cert55.lean — T39 cycle 396 (goal G116): rank ≥ 2 for 6 of the 7 congruent curves in 11601–11800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert55
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (11635, (true, 47385, 2, 1939275), (true, 7952541000625, 18592, 19347133262974427625)),
   (11641, (true, 582750551161, 1039, 444757250537224680), (false, 195370623, 148, 2290238544321)),
   (11659, (true, 22161089, 20, 101988395937), (true, 319696383889, 3740, 155474485700473287)),
   (11713, (true, 70225, 2, 13862415), (true, 429777, 2, 280071345)),
   (11715, (true, 499059, 5, 285461748), (true, 15360, 1, 1231200)),
   (11778, (false, 268203, 7, 264646395), (false, 8031348, 29, 16430237460))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert55

#print axioms Rank2Cert55.on_curve
#print axioms Rank2Cert55.indep
#print axioms Rank2Cert55.count
