/-
  bsd/Rank2Cert374.lean — T39 cycle 870 (goal G579): rank ≥ 2 for 3 of the 13 congruent curves in 75401–75600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert374
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (75426, (false, 41128314422, 1597, 38110209891718328), (false, 31332008750, 899, 9255953406114800)),
   (75545, (true, 39358945, 17, 205453692900), (true, 66994225, 22, 459477948225)),
   (75570, (true, 214245, 1, 92792925), (false, 336875, 3, 342929125))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert374

#print axioms Rank2Cert374.on_curve
#print axioms Rank2Cert374.indep
#print axioms Rank2Cert374.count
