/-
  bsd/Rank2Cert530.lean — T39 cycle 1230 (goal G780): rank ≥ 2 for 2 of the 4 congruent curves in 106601–106800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert530
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (106658, (true, 4973858, 1, 11090220960), (false, 99458, 1, 12149040)),
   (106777, (false, 946832, 3, 159938380), (true, 4174067162494441, 14775, 269669839889869247617136))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert530

#print axioms Rank2Cert530.on_curve
#print axioms Rank2Cert530.indep
#print axioms Rank2Cert530.count
