/-
  bsd/Rank2Cert502.lean — T39 cycle 1168 (goal G767): rank ≥ 2 for 4 of the 11 congruent curves in 101001–101200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert502
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (101010, (false, 86490, 1, 15345000), (true, 112554, 1, 16657992)),
   (101099, (true, 112651, 1, 16678200), (true, 1494368674414225, 20708, 57743591722827822008505)),
   (101122, (true, 108578, 1, 13029360), (false, 1729118, 9, 10527947200)),
   (101145, (false, 131769, 17, 10610710704), (true, 1646095, 1, 2107953100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert502

#print axioms Rank2Cert502.on_curve
#print axioms Rank2Cert502.indep
#print axioms Rank2Cert502.count
