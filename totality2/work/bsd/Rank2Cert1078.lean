/-
  bsd/Rank2Cert1078.lean — T39 cycle 2512 (goal G894): rank ≥ 2 for 2 of the 7 congruent curves in 216201–216400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1078
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (216258, (true, 17786850, 1, 75009533040), (true, 153375600, 23, 1265195819160)),
   (216354, (true, 414469897, 42, 3290895840709), (true, 389951540521, 1274, 105881724619279435))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1078

#print axioms Rank2Cert1078.on_curve
#print axioms Rank2Cert1078.indep
#print axioms Rank2Cert1078.count
