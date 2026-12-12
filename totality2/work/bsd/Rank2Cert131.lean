/-
  bsd/Rank2Cert131.lean — T39 cycle 483 (goal G200): rank ≥ 2 for 6 of the 8 congruent curves in 26801–27000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert131
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (26818, (false, 566766, 5, 269637648), (false, 1033272746, 2985, 7681012719371992)),
   (26826, (true, 46818, 1, 8302392), (true, 173793516, 79, 614729131380)),
   (26866, (true, 44541, 1, 7497735), (false, 17749728486, 877, 1409475629771160)),
   (26890, (false, 1288810, 7, 311037600), (true, 1139626706089, 4662, 1044430411979079413)),
   (26945, (false, 104329, 109, 103403129544), (false, 2274064, 41, 68218033884)),
   (26970, (false, 799350, 11, 2828779200), (true, 28830, 1, 1729800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert131

#print axioms Rank2Cert131.on_curve
#print axioms Rank2Cert131.indep
#print axioms Rank2Cert131.count
