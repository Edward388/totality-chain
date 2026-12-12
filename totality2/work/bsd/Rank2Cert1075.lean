/-
  bsd/Rank2Cert1075.lean — T39 cycle 2506 (goal G893): rank ≥ 2 for 2 of the 7 congruent curves in 215601–215800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1075
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (215715, (true, 648643179, 43, 13027592329992), (false, 10731, 5, 558649728)),
   (215754, (true, 216832, 1, 10055584), (false, 194579, 1, 41117615))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1075

#print axioms Rank2Cert1075.on_curve
#print axioms Rank2Cert1075.indep
#print axioms Rank2Cert1075.count
