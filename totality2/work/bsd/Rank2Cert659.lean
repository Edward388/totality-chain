/-
  bsd/Rank2Cert659.lean — T39 cycle 1510 (goal G837): rank ≥ 2 for 2 of the 4 congruent curves in 132401–132600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert659
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (132465, (true, 1759383025, 37, 73404262567900), (true, 60842940, 11, 457822429650)),
   (132553, (false, 93025, 1, 28800540), (true, 9878866074475225, 260563, 404983044397572088855860))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert659

#print axioms Rank2Cert659.on_curve
#print axioms Rank2Cert659.indep
#print axioms Rank2Cert659.count
