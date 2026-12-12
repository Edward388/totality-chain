/-
  bsd/Rank2Cert358.lean — T39 cycle 819 (goal G530): rank ≥ 2 for 2 of the 8 congruent curves in 72201–72400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert358
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (72289, (true, 80063, 1, 9737832), (false, 16486400, 33, 312553344320)),
   (72345, (true, 105625, 1, 25012000), (true, 294945, 2, 30969225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert358

#print axioms Rank2Cert358.on_curve
#print axioms Rank2Cert358.indep
#print axioms Rank2Cert358.count
