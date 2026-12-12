/-
  bsd/Rank2Cert399.lean — T39 cycle 933 (goal G622): rank ≥ 2 for 3 of the 8 congruent curves in 80401–80600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert399
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (80410, (false, 86496850, 59, 2475826181400), (true, 2013174, 5, 153895968)),
   (80481, (true, 3112897, 4, 5000268511), (true, 4964592012139321, 48896, 349541635196397019758445)),
   (80569, (true, 688231, 1, 567028440), (true, 4482168601, 223, 134513606766840))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert399

#print axioms Rank2Cert399.on_curve
#print axioms Rank2Cert399.indep
#print axioms Rank2Cert399.count
