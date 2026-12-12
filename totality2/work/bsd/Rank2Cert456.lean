/-
  bsd/Rank2Cert456.lean — T39 cycle 1066 (goal G707): rank ≥ 2 for 3 of the 10 congruent curves in 91801–92000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert456
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (91905, (true, 310249, 1, 165052468), (true, 55330495, 13, 395024428700)),
   (91930, (true, 14570905, 12, 23240593475), (true, 332519946173430625, 1766922, 96829526162021225327327375)),
   (91977, (true, 404600889, 50, 6696360149787), (false, 240039975, 242, 83371978373355))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert456

#print axioms Rank2Cert456.on_curve
#print axioms Rank2Cert456.indep
#print axioms Rank2Cert456.count
