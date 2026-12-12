/-
  bsd/Rank2Cert332.lean — T39 cycle 736 (goal G449): rank ≥ 2 for 3 of the 5 congruent curves in 67001–67200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert332
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (67009, (false, 57600, 1, 8217840), (true, 99912839000881, 37972, 254339446274608564905)),
   (67065, (true, 16600560, 7, 66298486500), (false, 55815, 1, 8784000)),
   (67106, (true, 948562, 3, 712383056), (false, 29776018, 149, 8127939103296))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert332

#print axioms Rank2Cert332.on_curve
#print axioms Rank2Cert332.indep
#print axioms Rank2Cert332.count
