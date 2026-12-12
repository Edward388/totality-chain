/-
  bsd/Rank2Cert441.lean — T39 cycle 1032 (goal G682): rank ≥ 2 for 4 of the 9 congruent curves in 88801–89000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert441
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (88881, (true, 1338649, 2, 1493195275), (true, 75261696, 25, 440520818256)),
   (88939, (true, 504811, 1, 353058000), (true, 4476400, 3, 9318298060)),
   (88978, (false, 18795424850, 1049, 13173666422701680), (true, 3631870225, 202, 5653856856615)),
   (88995, (true, 123420, 1, 30041550), (true, 97776835439089, 24242, 816901348252808375713))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert441

#print axioms Rank2Cert441.on_curve
#print axioms Rank2Cert441.indep
#print axioms Rank2Cert441.count
