/-
  bsd/Rank2Cert1174.lean — T39 cycle 2716 (goal G903): rank ≥ 2 for 2 of the 4 congruent curves in 235401–235600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1174
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (235410, (false, 178766, 1, 64760752), (true, 661390, 1, 502656400)),
   (235505, (true, 8678089039, 13, 808409828764188), (true, 415670325625, 771, 252336789229096000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1174

#print axioms Rank2Cert1174.on_curve
#print axioms Rank2Cert1174.indep
#print axioms Rank2Cert1174.count
