/-
  bsd/Rank2Cert444.lean — T39 cycle 1042 (goal G690): rank ≥ 2 for 3 of the 6 congruent curves in 89401–89600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert444
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (89434, (true, 19036153, 6, 81859024493), (true, 1995699533602009, 62568, 87771723102477576623645)),
   (89466, (false, 3459600, 17, 47659103640), (true, 763902, 1, 663066936)),
   (89490, (false, 7290, 7, 374398200), (true, 93100, 1, 7833700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert444

#print axioms Rank2Cert444.on_curve
#print axioms Rank2Cert444.indep
#print axioms Rank2Cert444.count
