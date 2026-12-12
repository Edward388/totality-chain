/-
  bsd/Rank2Cert906.lean — T39 cycle 2160 (goal G876): rank ≥ 2 for 2 of the 7 congruent curves in 181801–182000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert906
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (181905, (true, 14333621844529, 6606, 45184611946573601983), (false, 6276374544, 205, 345748808888604)),
   (181929, (true, 732633, 2, 72530667), (false, 3243237257, 513, 2720365878461608))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert906

#print axioms Rank2Cert906.on_curve
#print axioms Rank2Cert906.indep
#print axioms Rank2Cert906.count
