/-
  bsd/Rank2Cert940.lean — T39 cycle 2234 (goal G880): rank ≥ 2 for 2 of the 4 congruent curves in 188601–188800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert940
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (188706, (true, 4741926, 5, 1043522424), (false, 24276, 5, 735035868)),
   (188786, (true, 1979650, 3, 1429447040), (false, 36503650, 29, 933556546320))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert940

#print axioms Rank2Cert940.on_curve
#print axioms Rank2Cert940.indep
#print axioms Rank2Cert940.count
