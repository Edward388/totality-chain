/-
  bsd/Rank2Cert510.lean — T39 cycle 1186 (goal G772): rank ≥ 2 for 3 of the 6 congruent curves in 102601–102800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert510
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (102641, (true, 15495319, 5, 60153748872), (true, 48549193, 16, 284449721787)),
   (102666, (true, 732108, 1, 620225892), (true, 1308534, 1, 1492233120)),
   (102785, (true, 11126241361, 265, 893123371515984), (true, 697791583905025, 18368, 18409908278744363825025))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert510

#print axioms Rank2Cert510.on_curve
#print axioms Rank2Cert510.indep
#print axioms Rank2Cert510.count
