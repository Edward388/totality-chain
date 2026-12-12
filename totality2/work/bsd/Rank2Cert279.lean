/-
  bsd/Rank2Cert279.lean — T39 cycle 649 (goal G361): rank ≥ 2 for 2 of the 4 congruent curves in 56401–56600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert279
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (56459, (true, 255025, 2, 59828865), (true, 6769504729, 138, 549904212716885)),
   (56474, (true, 69938, 1, 10910328), (false, 43219975, 38, 454627200915))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert279

#print axioms Rank2Cert279.on_curve
#print axioms Rank2Cert279.indep
#print axioms Rank2Cert279.count
