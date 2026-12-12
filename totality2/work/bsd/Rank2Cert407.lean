/-
  bsd/Rank2Cert407.lean — T39 cycle 962 (goal G632): rank ≥ 2 for 2 of the 5 congruent curves in 82001–82200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert407
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (82041, (true, 174087, 1, 64064016), (false, 12903023, 48, 677399628871)),
   (82042, (true, 208658, 1, 87636360), (true, 73232332453, 921, 6171043728291085))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert407

#print axioms Rank2Cert407.on_curve
#print axioms Rank2Cert407.indep
#print axioms Rank2Cert407.count
