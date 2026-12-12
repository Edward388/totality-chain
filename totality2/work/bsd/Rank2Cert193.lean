/-
  bsd/Rank2Cert193.lean — T39 cycle 554 (goal G268): rank ≥ 2 for 2 of the 10 congruent curves in 39201–39400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert193
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (39338, (true, 180625, 2, 37692825), (false, 10946666250, 2273, 21233482839145200)),
   (39353, (false, 44246687, 36, 168723272465), (true, 18899238897, 457, 2339620506960660))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert193

#print axioms Rank2Cert193.on_curve
#print axioms Rank2Cert193.indep
#print axioms Rank2Cert193.count
