/-
  bsd/Rank2Cert1136.lean — T39 cycle 2628 (goal G899): rank ≥ 2 for 3 of the 10 congruent curves in 227801–228000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1136
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (227833, (false, 38617, 1, 44124120), (true, 1213371398577361, 71100, 13298759418431481423641)),
   (227905, (false, 209855, 1, 40720800), (false, 346206695, 39, 323693285300)),
   (227953, (true, 1088153, 1, 1109916060), (true, 10667572515625, 5609, 25793130130269349500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1136

#print axioms Rank2Cert1136.on_curve
#print axioms Rank2Cert1136.indep
#print axioms Rank2Cert1136.count
