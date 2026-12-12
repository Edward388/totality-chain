/-
  bsd/Rank2Cert367.lean — T39 cycle 848 (goal G558): rank ≥ 2 for 3 of the 8 congruent curves in 74001–74200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert367
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (74074, (true, 105413, 1, 24350403), (true, 333170838, 19, 6061737313632)),
   (74130, (true, 2616789, 1, 4231347813), (false, 32463270, 59, 1458579011400)),
   (74195, (true, 319225, 2, 66435525), (true, 51624881, 26, 87858172479))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert367

#print axioms Rank2Cert367.on_curve
#print axioms Rank2Cert367.indep
#print axioms Rank2Cert367.count
