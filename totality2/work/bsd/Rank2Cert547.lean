/-
  bsd/Rank2Cert547.lean — T39 cycle 1268 (goal G782): rank ≥ 2 for 2 of the 4 congruent curves in 110001–110200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert547
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (110010, (false, 19548150, 29, 399819340800), (true, 7077310, 1, 18825644600)),
   (110057, (false, 2598544, 5, 1457865396), (true, 48377645433, 38, 10640566430665275))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert547

#print axioms Rank2Cert547.on_curve
#print axioms Rank2Cert547.indep
#print axioms Rank2Cert547.count
