/-
  bsd/Rank2Cert123.lean — T39 cycle 475 (goal G192): rank ≥ 2 for 3 of the 11 congruent curves in 25201–25400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert123
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (25233, (false, 1365952223, 812, 612815874549425), (true, 41755440804025, 39422, 92687114358422273755)),
   (25234, (true, 42284, 1, 6976860), (false, 8435855098, 983, 2101234631543784)),
   (25259, (true, 525625, 2, 373971675), (true, 828269, 5, 487786728))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert123

#print axioms Rank2Cert123.on_curve
#print axioms Rank2Cert123.indep
#print axioms Rank2Cert123.count
