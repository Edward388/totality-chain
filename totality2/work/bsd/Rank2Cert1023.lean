/-
  bsd/Rank2Cert1023.lean — T39 cycle 2402 (goal G888): rank ≥ 2 for 6 of the 9 congruent curves in 205201–205400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1023
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (205226, (true, 206082, 1, 8518056), (false, 195223, 2, 352302699)),
   (205233, (true, 314608, 1, 133745500), (true, 546941899730521, 51615, 327203945560792533556)),
   (205249, (false, 5465207, 6, 11625200477), (true, 1436018974415281, 40434, 52911129068990514700415)),
   (205257, (true, 2208508071025, 1266, 3245458061007340255), (false, 4413279663, 172, 277080716175705)),
   (205265, (true, 721122546375625, 42021, 16741052114428606033000), (true, 9180394996844722225, 6486988, 9421417755786730381108169175)),
   (205387, (false, 5004139, 5, 2573495484), (true, 349026916225, 144, 206184515139582785))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert1023

#print axioms Rank2Cert1023.on_curve
#print axioms Rank2Cert1023.indep
#print axioms Rank2Cert1023.count
