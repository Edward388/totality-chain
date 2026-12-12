/-
  bsd/Rank2Cert632.lean — T39 cycle 1456 (goal G831): rank ≥ 2 for 2 of the 13 congruent curves in 127001–127200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert632
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (127065, (false, 1359015, 62, 569403016875), (true, 221563225, 37, 2042608712300)),
   (127185, (false, 6753615, 53, 928278242100), (true, 6904746465, 184, 448512623686575))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert632

#print axioms Rank2Cert632.on_curve
#print axioms Rank2Cert632.indep
#print axioms Rank2Cert632.count
