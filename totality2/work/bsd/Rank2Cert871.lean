/-
  bsd/Rank2Cert871.lean — T39 cycle 2082 (goal G873): rank ≥ 2 for 3 of the 5 congruent curves in 174801–175000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert871
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (174865, (true, 727609, 1, 602460252), (true, 35690049, 8, 202462838943)),
   (174867, (false, 426730128, 79, 20749531158180), (true, 78775146501501025, 657098, 6305487445667313769160105)),
   (174986, (true, 201898, 1, 45252528), (false, 7399350, 169, 13594806242640))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert871

#print axioms Rank2Cert871.on_curve
#print axioms Rank2Cert871.indep
#print axioms Rank2Cert871.count
