/-
  bsd/Rank2Cert153.lean — T39 cycle 508 (goal G224): rank ≥ 2 for 4 of the 7 congruent curves in 31201–31400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert153
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (31234, (true, 33282, 1, 2097024), (true, 123202513, 4, 1367495093223)),
   (31290, (true, 183750, 1, 77616000), (true, 27973260, 17, 140006166300)),
   (31297, (true, 8231111, 5, 23508053016), (false, 81387551, 60, 702891331793)),
   (31369, (true, 5547487, 1, 13065844836), (true, 4031827059481, 10285, 4598508472414917996))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert153

#print axioms Rank2Cert153.on_curve
#print axioms Rank2Cert153.indep
#print axioms Rank2Cert153.count
