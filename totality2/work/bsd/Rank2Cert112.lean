/-
  bsd/Rank2Cert112.lean — T39 cycle 463 (goal G180): rank ≥ 2 for 2 of the 6 congruent curves in 23001–23200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert112
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (23001, (true, 485809, 4, 221043095), (true, 1730553, 1, 2276349768)),
   (23010, (true, 34810, 1, 4873400), (true, 473850, 1, 325798200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert112

#print axioms Rank2Cert112.on_curve
#print axioms Rank2Cert112.indep
#print axioms Rank2Cert112.count
