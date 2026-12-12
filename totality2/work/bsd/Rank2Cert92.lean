/-
  bsd/Rank2Cert92.lean — T39 cycle 442 (goal G159): rank ≥ 2 for 3 of the 6 congruent curves in 19001–19200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert92
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (19065, (true, 1755625, 3, 2315066500), (true, 19375, 1, 480500)),
   (19106, (true, 37538, 1, 6260352), (true, 47511270088581601, 1332186, 7254147050949447719550415)),
   (19194, (true, 208849, 2, 88760825), (true, 2051322, 1, 2937864384))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert92

#print axioms Rank2Cert92.on_curve
#print axioms Rank2Cert92.indep
#print axioms Rank2Cert92.count
