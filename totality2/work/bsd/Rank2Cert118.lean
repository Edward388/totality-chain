/-
  bsd/Rank2Cert118.lean — T39 cycle 469 (goal G186): rank ≥ 2 for 5 of the 8 congruent curves in 24201–24400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert118
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (24211, (false, 20339, 1, 1873080), (false, 60499879, 50, 14221282581)),
   (24297, (false, 275625, 13, 2150889300), (true, 24375, 1, 304200)),
   (24305, (true, 477204025, 62, 10222778763675), (true, 22797231497725441, 322710, 3420815365042188622403239)),
   (24361, (false, 518400, 13, 2940653520), (true, 355671061721852881, 3754723, 55147883342540502864450360)),
   (24395, (true, 1050625, 6, 591081625), (true, 38556, 1, 5862654))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert118

#print axioms Rank2Cert118.on_curve
#print axioms Rank2Cert118.indep
#print axioms Rank2Cert118.count
