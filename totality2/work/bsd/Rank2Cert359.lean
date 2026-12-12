/-
  bsd/Rank2Cert359.lean — T39 cycle 822 (goal G533): rank ≥ 2 for 2 of the 10 congruent curves in 72401–72600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert359
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (72410, (false, 24336, 1, 10638888), (true, 203732714843436025, 347432, 91873680211351008160915725)),
   (72570, (true, 174951756, 43, 1484915525604), (true, 822929286, 55, 22751711792784))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert359

#print axioms Rank2Cert359.on_curve
#print axioms Rank2Cert359.indep
#print axioms Rank2Cert359.count
