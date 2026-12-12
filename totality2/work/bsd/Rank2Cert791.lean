/-
  bsd/Rank2Cert791.lean — T39 cycle 1896 (goal G856): rank ≥ 2 for 2 of the 8 congruent curves in 158801–159000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert791
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (158802, (true, 63361998, 1, 504361504080), (true, 2566712850, 113, 79723803968640)),
   (158865, (true, 20762721, 2, 94563361431), (false, 172304, 7, 3230468956))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert791

#print axioms Rank2Cert791.on_curve
#print axioms Rank2Cert791.indep
#print axioms Rank2Cert791.count
