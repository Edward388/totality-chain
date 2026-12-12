/-
  bsd/Rank2Cert277.lean — T39 cycle 647 (goal G359): rank ≥ 2 for 2 of the 7 congruent curves in 56001–56200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert277
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (56155, (true, 320589025, 38, 5553497431575), (true, 324559861647025, 47276, 5392247237089220081175)),
   (56161, (false, 204687, 4, 395849097), (true, 61436269521101281, 170561, 15222417737470335377150880))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert277

#print axioms Rank2Cert277.on_curve
#print axioms Rank2Cert277.indep
#print axioms Rank2Cert277.count
