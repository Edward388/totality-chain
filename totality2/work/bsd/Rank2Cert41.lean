/-
  bsd/Rank2Cert41.lean — T39 cycle 381 (goal G102): rank ≥ 2 for 9 of the 12 congruent curves in 8801–9000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert41
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (8809, (true, 15053063, 41, 10497027408), (true, 38800441, 7, 241672991160)),
   (8835, (true, 20815260, 43, 58855147650), (true, 23275, 1, 3285100)),
   (8866, (true, 21142, 1, 2790744), (false, 1193237678, 477, 56185358861744)),
   (8890, (true, 7903210, 13, 21812859600), (true, 225806, 5, 18967704)),
   (8897, (true, 2553439, 15, 2533011488), (true, 169650625, 127, 1178684558400)),
   (8906, (true, 168437353, 54, 2159898125077), (true, 706354521601, 8436, 262063283938273025)),
   (8931, (false, 7056, 1, 459900), (true, 157323, 1, 62299908)),
   (8970, (true, 2682030, 17, 1126452600), (true, 9984, 1, 438048)),
   (8979, (true, 835777, 8, 554807519), (true, 309513649, 184, 1023867298025))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 9 := rfl

end Rank2Cert41

#print axioms Rank2Cert41.on_curve
#print axioms Rank2Cert41.indep
#print axioms Rank2Cert41.count
