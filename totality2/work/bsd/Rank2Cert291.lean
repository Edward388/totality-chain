/-
  bsd/Rank2Cert291.lean — T39 cycle 662 (goal G374): rank ≥ 2 for 2 of the 6 congruent curves in 58801–59000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert291
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (58857, (false, 81550847, 52, 1234181553535), (true, 2423392725625, 4278, 3379406345966764475)),
   (58929, (true, 2009631, 5, 1937638404), (true, 16685337783361, 6378, 67448688856840669625))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert291

#print axioms Rank2Cert291.on_curve
#print axioms Rank2Cert291.indep
#print axioms Rank2Cert291.count
