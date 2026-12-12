/-
  bsd/Rank2Cert567.lean — T39 cycle 1312 (goal G786): rank ≥ 2 for 4 of the 9 congruent curves in 114001–114200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert567
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (114019, (true, 19065177, 4, 82863614301), (true, 1006445994068089, 46384, 30966085644940184004915)),
   (114034, (false, 80389012, 251, 64409949231012), (false, 10350, 1, 11553360)),
   (114081, (true, 115521153, 31, 391382949672), (true, 2571578441397289, 95288, 119359597264400176735445)),
   (114114, (true, 117117, 1, 9018009), (true, 198198, 1, 72144072))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert567

#print axioms Rank2Cert567.on_curve
#print axioms Rank2Cert567.indep
#print axioms Rank2Cert567.count
