/-
  bsd/Rank2Cert393.lean — T39 cycle 919 (goal G613): rank ≥ 2 for 2 of the 7 congruent curves in 79201–79400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert393
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (79339, (true, 5465313, 8, 4725972783), (true, 222278281, 52, 867208448475)),
   (79386, (false, 22095366, 25, 208822141152), (true, 109989, 1, 25247475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert393

#print axioms Rank2Cert393.on_curve
#print axioms Rank2Cert393.indep
#print axioms Rank2Cert393.count
