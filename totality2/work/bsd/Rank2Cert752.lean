/-
  bsd/Rank2Cert752.lean — T39 cycle 1696 (goal G847): rank ≥ 2 for 3 of the 5 congruent curves in 151001–151200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert752
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (151081, (false, 476847, 4, 1636442073), (true, 31734215881, 449, 1587013156332120)),
   (151130, (true, 15035650, 3, 58062932200), (true, 151468870, 31, 529261681200)),
   (151145, (true, 168551280, 23, 1926377261100), (true, 1404825361, 95, 12588827277516))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert752

#print axioms Rank2Cert752.on_curve
#print axioms Rank2Cert752.indep
#print axioms Rank2Cert752.count
