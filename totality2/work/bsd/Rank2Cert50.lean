/-
  bsd/Rank2Cert50.lean — T39 cycle 391 (goal G111): rank ≥ 2 for 6 of the 9 congruent curves in 10601–10800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert50
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (10619, (true, 395641, 6, 64117115), (true, 13357, 1, 936396)),
   (10626, (true, 35574, 1, 6403320), (true, 11638, 1, 512072)),
   (10635, (false, 582135, 38, 11708581725), (true, 9434819689, 418, 898482630826963)),
   (10649, (true, 4930487, 7, 10886515296), (true, 383890528921, 5873, 69154958643573480)),
   (10730, (true, 16650, 1, 1642800), (false, 17158720, 157, 1093265350800)),
   (10785, (true, 57660, 1, 13601250), (true, 59940015, 71, 195403849200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert50

#print axioms Rank2Cert50.on_curve
#print axioms Rank2Cert50.indep
#print axioms Rank2Cert50.count
