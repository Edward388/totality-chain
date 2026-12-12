/-
  bsd/Rank2Cert531.lean — T39 cycle 1232 (goal G780): rank ≥ 2 for 3 of the 10 congruent curves in 106801–107000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert531
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (106834, (false, 773150, 3, 502606720), (false, 48680818676, 1705, 67676099665954668)),
   (106945, (true, 6108805345, 166, 418225300025175), (true, 327729440373262225, 1685256, 70469836381883509832219975)),
   (106995, (true, 108045, 1, 4939200), (false, 7882980, 11, 28834013250))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert531

#print axioms Rank2Cert531.on_curve
#print axioms Rank2Cert531.indep
#print axioms Rank2Cert531.count
